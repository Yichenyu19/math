
const n=6, top=63, adj=[52,52,19,16,15,3];
const complement=adj.map((m,i)=>top^(1<<i)^m);
const pg=[0,0,3,0,15,3], ph=[0,1,32,39,32,0];
function verifyPoset(adj,p){
  for(let i=0;i<n;i++){
    let und=p[i];
    if(und&(1<<i)) throw Error("loop");
    for(let j=0;j<n;j++){
      if(p[j]&(1<<i)){
        if(und&(1<<j)) throw Error("digon");
        und|=1<<j;
      }
      if((p[i]&(1<<j))&&(p[j]&~p[i])) throw Error("transitivity");
    }
    if(und!==adj[i]) throw Error("skeleton");
  }
}
verifyPoset(adj,pg);verifyPoset(complement,ph);
const choices=Array.from({length:64},(_,m)=>m);
const stable=(adj,m)=>!adj.some((q,i)=>((m>>i)&1)&&(q&m));
const st=choices.filter(m=>stable(adj,m));
const cl=choices.filter(m=>stable(complement,m));
function pts(L,first,scale){
  return L.flatMap(m=>[1,-1].map(s=>[first*s,...Array.from({length:n},(_,i)=>scale*s*((m>>i)&1))]));
}
const A=pts(st,1,1),B=pts(cl,-1,2);

function flags(X,Y){
  const dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i],0);
  const fac=Y.map(y=>X.reduce((m,x,j)=>dot(x,y)===1?m|(1n<<BigInt(j)):m,0n));
  const top=(1n<<BigInt(X.length))-1n;
  const closure=new Set([top]);
  for(const f of fac)for(const m of [...closure]) closure.add(f&m);
  const P=1000000007n, mod=x=>(x%P+P)%P;
  function rank(m){
    const V=X.filter((_,j)=>m&(1n<<BigInt(j)));
    if(!V.length) return -1;
    const T=V.slice(1).map(v=>v.map((x,i)=>BigInt(x-V[0][i])));
    let r=0;
    for(let c=0;c<7;c++){
      const j=T.findIndex((a,i)=>i>=r&&a[c]!==0n);
      if(j<0)continue;
      [T[j],T[r]]=[T[r],T[j]];
      for(let k=r+1;k<T.length;k++)if(T[k][c]!==0n){
        const a=T[r][c],b=T[k][c];
        for(let l=c;l<7;l++)T[k][l]=mod(a*T[k][l]-b*T[r][l]);
      }
      r++;
    }
    return r;
  }
  const layers=Array.from({length:9},()=>[]);
  for(const face of closure) layers[rank(face)+1].push(face);
  let w=new Map([[0n,1n]]);
  for(let d=1;d<=8;d++){
    const S=new Map();
    for(const m of layers[d]){
      let q=0n;
      for(const [s,k] of w) if((m&s)===s)q+=k;
      S.set(m,q);
    }
    w=S;
  }
  return [layers.map(x=>x.length).reverse(),w.get(top).toString()];
}
const pop=m=>m?pop(m>>1)+(m&1):0;
function betaVolume(pred){
  const e=[1];
  for(let m=1;m<=top;m++){
    e[m]=0;
    for(let i=0;i<n;i++) if((m&(1<<i))&&!(pred[i]&m))e[m]+=e[m^(1<<i)];
  }
  const v=Array(7).fill(0);
  for(let m=0;m<=top;m++)v[pop(m)]+=e[m]*e[top^m];
  return [v,2*v.reduce((a,b)=>a+b,0)];
}
const [vl,va]=betaVolume(pg),[wl,vb]=betaVolume(ph);
const [levels,F]=flags(A,B);
if(va!==1104||vb!==1192||F!=="696384"||levels.join()!=="1,34,224,604,820,592,216,32,1")throw Error("certificate");
const fnNumer=BigInt(F)-128n*5040n, mNumer=BigInt(64*va*vb)-16384n*5040n;
const scaledDiff=128n*fnNumer-4n*mNumer;
if(scaledDiff!==-24576n)throw Error("gap");
console.log(st,cl,vl,wl,va,vb,levels,F,fnNumer.toString(),mNumer.toString(),scaledDiff.toString());
