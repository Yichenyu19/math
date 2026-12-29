'use strict';

// Ivanov Conjecture 5.1, n=7, k=3. No floats, libraries or files.
// All matrices of radicals use a pair [a,b] for a+b*sqrt(3).
const types=[
  "+++++++++++++++++++-++++++++-----+-",
  "+++++++++++++++++++-++++++++--+----",
  "+++++++++++++++++++-+++++++++-+----",
  "++++++++++++++++++++++++++--++--+++",
  "++++++++++++++++++++++++++-+++--+++",
  "+++++++++++++++++++++++++++++-+----",
  "+++++++++++++++++++++++++++++-++---",
  "+++++++++++++++++++++++++++++-+++--",
  "+++++++++++++++++++++++++++++++++--",
  "++++++++++++++++++++++++++++++++++-",
  "+++++++++++++++++++++++++++++++++++"
];
const U=[[-14295,2399,64057],[-3891,-56415,-33401],[58837,-12920,-27017],[26576,-32544,48859],[52459,23137,32732],[30671,-55692,10501],[-43816,-44144,21963]].map(row=>row.map(BigInt));
const n=7, I=[];
for(let k=2;k<n;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++)I.push([i,j,k]); // colex
const idx=new Map(I.map((T,i)=>[T.join(','),i]));
const assert=(a,msg)=>{ if(!a) throw Error(msg); };
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const matrix=(d,f)=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>f(i,j)));
const mult=(A,B)=>matrix(A.length,(i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0n));
const det3=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
const abs=x=>x<0n?-x:x;
const Snum=I.reduce((s,T)=>s+abs(det3(...T.map(i=>U[i]))),0n);
const G=matrix(3,(i,j)=>U.reduce((s,r)=>s+r[i]*r[j],0n));
const Gdet=det3(...G);
assert(Gdet>0n && 10000n**2n*Snum**2n>56038n**2n*Gdet,'strict witness');
const unit=100000000n;
// sqrt(3/7) > .65465367, and lambda=2+sqrt(3) < 3.73205081.
assert(7n*65465367n**2n<3n*unit**2n && 173205081n**2n>3n*unit**2n,'radical comparisons');
// x = V*sqrt(3/7) > lambda - (465/20000)*(lambda-1).
assert(2n*56038n*65465367n > 19535n*373205081n+465n*unit,'trace threshold');

const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const pmul=([a,b],[c,d])=>[a*c+3n*b*d,a*d+b*c];
const scale=([a,b],z)=>[a*z,b*z];
const divide=([a,b],[c,d])=>{
  const z=c*c-3n*d*d, x=a*c-3n*b*d, y=b*c-a*d;
  assert(z!==0n && x%z===0n && y%z===0n,'exact Bareiss division');
  return [x/z,y/z];
};
const sgn=x=>x>0n?1:x<0n?-1:0;
function sign([a,b]){
  if(a===0n) return sgn(b);
  if(b===0n || sgn(a)===sgn(b)) return sgn(a);
  return sgn(a)*sgn(a*a-3n*b*b);
}
const D=[96n,48n]; // (6+4sqrt(3))*8sqrt(3)>0
const minor=(s,i,j,k)=>{
  if(i===j || i===k || j===k)return 0n;
  const p=([i,j,k].sort((x,y)=>x-y)).join(',');
  const o=(+(i>j)+ +(i>k)+ +(j>k))%2?-1n:1n;
  return s[idx.get(p)]==='+'?o:-o;
};
function matrices(s,h){
  const A=matrix(n,(i,j)=>minor(s,h,i,j)), A2=mult(A,A);
  const J=matrix(n,(i,j)=>i===j&&i!==h?1n:0n);
  const S=matrix(n,(i,j)=>-A2[i][j]), S2=mult(S,S);
  const St=matrix(n,(i,j)=>S[i][j]-J[i][j]);
  const C=mult(St,matrix(n,(i,j)=>S2[i][j]-14n*S[i][j]+J[i][j]));
  assert(C.every(row=>row.every(x=>x===0n)) && S.reduce((t,r,i)=>t+r[i],0n)===30n,'skew spectrum');
  const X=mult(St,matrix(n,(i,j)=>S[i][j]-7n*J[i][j]));
  return matrix(n,(i,j)=>[X[i][j],4n*St[i][j]]); // D times top spectral projector E_h
}
function compound(M){
  const C=matrix(I.length,()=>[0n,0n]);
  for(let j=0;j<I.length;j++)for(let k=0;k<3;k++)for(let a=0;a<n;a++){
    let T=[...I[j]];T[k]=a;
    if(new Set(T).size!==3)continue;
    const sign=(+(T[0]>T[1])+ +(T[0]>T[2])+ +(T[1]>T[2]))%2?-1n:1n;
    T.sort((x,y)=>x-y);
    const i=idx.get(T.join(','));
    C[i][j]=add(C[i][j],scale(M[a][I[j][k]],sign));
  }
  return C;
}
function positiveDefinite(H){
  let prev=[1n,0n], minDigit=Infinity,maxDigit=0;
  for(let k=0;k<H.length;k++){
    const pivot=H[k][k];
    assert(sign(pivot)===1,'leading principal minor '+(k+1));
    const digits=pivot[0].toString().replace('-','').length;
    minDigit=Math.min(minDigit,digits);maxDigit=Math.max(maxDigit,digits);
    for(let i=k+1;i<H.length;i++)for(let j=i;j<H.length;j++){
      const upd=divide(sub(pmul(pivot,H[i][j]),pmul(H[i][k],H[k][j])),prev);
      H[i][j]=upd;H[j][i]=upd;
    }
    prev=pivot;
  }
  return [H.length,minDigit,maxDigit];
}
// Self-contained exhaustive covering of every realizable sign case. No appeal to
// a claim that any abstract arrangement is realizable.
function verifySignCover(){
  const rest=I.filter(T=>T[0]!==0), jdx=new Map(rest.map((T,i)=>[T.join(','),i]));
  const gaps=[];
  for(let h=0;h<n;h++){
    const ix=Array.from({length:n},(_,i)=>i).filter(i=>i!==h);
    // A term with sorted distinct index D has sign (-1)^inversions times
    // fixed positive if 0 in D, otherwise mask's variable bit.
    function factor(i,j){
      const s=(+(h>i)+ +(h>j)+ +(i>j))%2;
      const T=[h,i,j].sort((x,y)=>x-y);
      return [s, T[0]===0?0:1<<jdx.get(T.join(','))];
    }
    function term(b,c,d,e,sgn){
      const [s,B]=factor(b,c),[t,E]=factor(d,e);
      return [s^t^sgn,B,E];
    }
    for(let b=0;b<6;b++)for(let c=b+1;c<6;c++)for(let d=c+1;d<6;d++)for(let e=d+1;e<6;e++){
      const [i,j,k,l]=[ix[b],ix[c],ix[d],ix[e]];
      gaps.push([term(i,j,k,l,0),term(i,k,j,l,1),term(i,l,j,k,0)]);
    }
  }
  const covered=new Set(), counts=[];
  for(const s of types){
    const own=new Set();
    for(let h=0;h<n;h++)for(const v of [1,-1])for(let c=0;c<64;c++){
      const ix=Array.from({length:n},(_,i)=>i).filter(i=>i!==h);
      const eps=(i)=>i===h?v:((1<<ix.indexOf(i))&c)?-1:1;
      const deg=ix.map(i=>ix.reduce((t,j)=>t+ +(i!==j && Number(minor(s,h,i,j))*v*eps(i)*eps(j)<0),0));
      if(new Set(deg).size!==6)continue;
      const order=ix.map((i,j)=>[deg[j],i]).sort((a,b)=>a[0]-b[0]).map(a=>a[1]);
      for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)
        assert(Number(minor(s,h,order[i],order[j]))*v*eps(order[i])*eps(order[j])===1,'transitive sign tournament');
      let mask=0;
      rest.forEach(([i,j,k],b)=>{
        const [p,q,r]=[order[i-1],order[j-1],order[k-1]];
        if(Number(minor(s,p,q,r))*eps(p)*eps(q)*eps(r)<0)mask |= 1<<b;
      });
      own.add(mask);covered.add(mask);
    }
    counts.push(own.size);
  }
  let direct=0;
  outer: for(let m=0;m<1<<20;m++){
    for(const [a,b,c] of gaps){
      const t=([s,B,E])=>s^ +(!!(m&B))^ +(!!(m&E));
      const x=t(a);
      if(x===t(b) && x===t(c))continue outer;
    }
    assert(covered.has(m),'missed sign mask '+m);
    direct++;
  }
  assert(direct===covered.size,'exact normalized catalogue count');
  return {normalizedMasks:direct,orbits:counts};
}

function run(){
 const receipt=[];
 for(let h=0;h<types.length;h++){
   const s=types[h];
   assert(s.length===35 && /^[+-]+$/.test(s),'chirotope string');
   let w=(h===4?[0,0,13,13,0,0,2]:[1,1,1,1,1,1,1]).map(BigInt);
   let d=(h===4?[1,1,-3,-3,1,1,2]:[0,0,0,0,0,0,0]).map(BigInt);
   const W=w.reduce((a,b)=>a+b,0n);
   assert(w.every(x=>x>=0n)&&W>0n&&d.reduce((a,b)=>a+b,0n)===0n,'positive weights and zero trace price');
   const E=Array.from({length:n},(_,i)=>matrices(s,i));
   const M=matrix(n,(i,j)=>E.reduce((t,V,h)=>add(t,scale(V[i][j],w[h])),i===j?scale(D,d[i]):[0n,0n]));
   const L=compound(M), H=matrix(L.length,(i,j)=>sub(i===j?scale(D,19535n*W):[0n,0n],scale(L[i][j],10000n)));
   for(let i=0;i<H.length;i++)for(let j=0;j<i;j++)assert(H[i][j].every((x,k)=>x===H[j][i][k]),'compound symmetry');
   receipt.push([h+1,...positiveDefinite(H)]);
 }
 return {...verifySignCover(),detGram:Gdet.toString(),sumMinors:Snum.toString(),witnessSquaredDifference:(10000n**2n*Snum**2n-56038n**2n*Gdet).toString(),typesLeadingMinorChecks:receipt};
}
const receipt=run();
if(typeof console!=='undefined')console.log(JSON.stringify(receipt));

