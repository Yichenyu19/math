const text = x => console.log(JSON.stringify(x,null,2));
const store = () => {};

const S=10n**100n;
const abs=x=>x<0n?-x:x;
function fl(a,b){if(b<=0n)throw Error("denom");let q=a/b;return a<0n&&a%b!==0n?q-1n:q}
function ce(a,b){return -fl(-a,b)}
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
function I(n,d=1){n=BigInt(n);d=BigInt(d);return [fl(n*S,d),ce(n*S,d)]}
const Z=I(0),O=I(1);
function add(a,b){return[a[0]+b[0],a[1]+b[1]]}
function neg(a){return[-a[1],-a[0]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return[fl(min(v),S),ce(max(v),S)]}
function sc(a,n,d=1){return mul(a,I(n,d))}
function norm(a){return max([abs(a[0]),abs(a[1])])}
function upmul(a,b){return ce(a*b,S)}
const N=64, D=5;
function Bessel(X,l){let c=[O],p=O;for(let k=1;k<=N+1;k++){p=sc(mul(p,neg(X)),1,BigInt(k)*BigInt(k+l+1));if(k<=N)c.push(p)}
// For k>=N+1 the weighted coefficient ratio for s<=D is <=1/100.
return {c,e:Array.from({length:D+1},(_,s)=>2n*norm(p)*BigInt(N+2)**BigInt(s))}
}
function eval1(P){let r=Z;for(const a of P.c)r=add(r,a);return[r[0]-P.e[0],r[1]+P.e[0]]}
function sign(a){return a[0]>0n?1:a[1]<0n?-1:0}
function isolate(l,lo,hi){let L=BigInt(lo)*S,H=BigInt(hi)*S;let sl=sign(eval1(Bessel([L,L],l))),sh=sign(eval1(Bessel([H,H],l)));if(sl!==1||sh!==-1)throw Error("root bracket");for(let n=0;n<180;n++){let M=(L+H)/2n,sm=sign(eval1(Bessel([M,M],l)));if(sm===0)throw Error("unresolved root bracket "+n);if(sm===sl)L=M;else H=M;}return[L,H]}
function C(a){return {c:[a],e:Array(D+1).fill(0n)}}
function pn(P,s){let v=0n;for(let i=0;i<P.c.length;i++)v+=norm(P.c[i])*BigInt(i+1)**BigInt(s);return v}
function addP(P,Q){let c=Array.from({length:Math.max(P.c.length,Q.c.length)},(_,i)=>add(P.c[i]||Z,Q.c[i]||Z));let len=Math.min(P.e.length,Q.e.length);return{c,e:Array.from({length:len},(_,s)=>P.e[s]+Q.e[s])}}
function plus(...P){return P.reduce(addP)}
function minus(P,Q){return plus(P,scale(Q,-1))}
function times(P,Q){let c=Array(P.c.length+Q.c.length-1).fill(Z);for(let i=0;i<P.c.length;i++)for(let j=0;j<Q.c.length;j++)c[i+j]=add(c[i+j],mul(P.c[i],Q.c[j]));let len=Math.min(P.e.length,Q.e.length);return {c,e:Array.from({length:len},(_,s)=>upmul(pn(P,s),Q.e[s])+upmul(pn(Q,s),P.e[s])+upmul(P.e[s],Q.e[s]))}}
function scale(P,n,d=1){return times(C(I(n,d)),P)}
function deriv(P){return{c:P.c.length===1?[Z]:P.c.slice(1).map((v,i)=>sc(v,i+1)),e:P.e.slice(1)}}
function divt(P){if(P.c.length===1)throw Error("divt");return{c:P.c.slice(1),e:P.e}}
function div1mt(P){let v=Z,c=[];for(let i=P.c.length-1;i>=1;i--){v=sub(v,P.c[i]);c.push(v)}c.reverse();return {c,e:P.e.slice(1)}}
// divt and div1mt require the exact analytic inputs vanish respectively at t=0 or t=1;
// they compute (P-P(0))/t and (P-P(1))/(1-t) and bound the corresponding error transforms.
const t={c:[Z,O],e:Array(D+1).fill(0n)},one=C(O),mt=minus(one,t);
const sq=P=>times(P,P);
const prod=(...P)=>P.reduce(times,one);
function poly(nums,d=1){return{c:nums.map(v=>I(v,d)),e:Array(D+1).fill(0n)}}
function bin(n,k){let q=1n;k=Math.min(k,n-k);for(let i=1;i<=k;i++)q=q*BigInt(n+1-i)/BigInt(i);return q}
function certify(P,name){if(P.e.length<1)throw Error("error missing");
 // truncate degree to 50, add omitted coefficient sup to uniform error
 const a=P.c.slice(0,51),eps=P.e[0]+P.c.slice(51).reduce((s,v)=>s+norm(v),0n),n=a.length-1;let b=[];
 for(let k=0;k<=n;k++){let x=Z;for(let i=0;i<=k;i++)x=add(x,sc(a[i],bin(k,i),bin(n,i)));b.push(x)}
 let nodes=0,maxdepth=0,lo=null;
 function recurse(b,d){nodes++;maxdepth=Math.max(maxdepth,d);let m=min(b.map(x=>x[0]))-eps;
 if(m>0n){lo=lo===null||m<lo?m:lo;return}
 if(d>=24)throw Error("certificate fail "+name+" depth "+d+" min "+Number(m)/Number(S));
 let L=[b[0]],R=[b[n]],cur=b;for(let j=1;j<=n;j++){let next=[];for(let i=0;i<cur.length-1;i++)next.push(sc(add(cur[i],cur[i+1]),1,2));cur=next;L.push(cur[0]);R.push(cur[cur.length-1]);}
 recurse(L,d+1);recurse(R.reverse(),d+1)
 }
 recurse(b,0);return {name,n,nodes,maxdepth,lowerInteger:lo.toString(),tailInteger:eps.toString(),minLower:Number(lo)/Number(S)}
}
const X=isolate(0,3,4),Y=isolate(1,6,7);
const P=[0,1,2,3].map(l=>Bessel(X,l)),A=div1mt(P[0]),B=div1mt(Bessel(Y,1));
const Ap=deriv(A),Bp=deriv(B),T=plus(times(A,B),scale(prod(t,minus(times(A,Bp),times(B,Ap))),2)),C0=div1mt(T);
const th=C(I(7,10)),x=C(X),kA=C(eval1(sq(A))),kB=C(eval1(sq(B)));
const tests=[certify(A,"A"),certify(B,"B"),certify(C0,"C=AB eta/(1-t)")];
for(let l=1;l<=3;l++){
 let Z=P[l];tests.push(certify(Z,"P"+l));
 let core=plus(prod(mt,plus(scale(times(A,Z),l),scale(prod(t,A,deriv(Z)),2),scale(prod(t,Ap,Z),-2))),scale(prod(t,A,Z),2));
 let subtr=scale(prod(sq(A),B,Z),l===3?20:l,l===3?7:1);
 let G=minus(times(C0,core),subtr);
 tests.push(certify(l===3?G:divt(G),"G"+l+(l===3?"":"/t")))
}
const yin=poly([10000,-25385,-5593,-967,1858,4782,-3741],10000);
const inner=plus(C(I(3)),scale(times(x,t),-4),scale(yin,-2),scale(sq(yin),-1),scale(times(t,deriv(yin)),-2));
const Wden=prod(kB,sq(A)),Wnum=prod(kA,t,sq(B));
const Pnum=minus(times(plus(one,th),Wden),Wnum);
const Vinner=divt(plus(prod(Pnum,sq(A),inner),
scale(prod(kA,t,B,C0,plus(scale(prod(t,minus(A,times(mt,Ap))),2),prod(mt,A,yin))),2),
scale(prod(kA,t,sq(B),sq(A)),-2)));
tests.push(certify(Vinner,"V interior / t"));
// s=1/r; s*y_out = -1.42-1.42s+1.1567s^2-0.5076s^3+0.2317s^4
const pOut=poly([-14200,-14200,11567,-5076,2317],10000);
// s^2 (2y+y^2+r y') = 3s pOut + pOut^2 - s^2 pOut'
const a0=scale(minus(C(Y),times(plus(one,th),C(X))),4),b0=plus(C(I(-5)),scale(th,3));
const Vout=minus(plus(a0,prod(b0,sq(t))),times(th,plus(scale(times(t,pOut),3),sq(pOut),scale(prod(sq(t),deriv(pOut)),-1))));
tests.push(certify(Vout,"V exterior times s^2"));
const d0=sc(sub(Y,X),4),D0=sub(d0,I(3)),AA=sc(sub(Y,mul(I(17,10),X)),4);
const Jlead=sub(AA,mul(I(7,10),I(49,25)));
const Jlin=mul(I(7,10),mul(I(17,5),I(7,5)));
const Jconst=sub(mul(I(7,10),I(-11,25)),I(3));
const scalarChecks=[["F exterior",sub(D0,I(40,7))],["J exterior leading",Jlead],["J exterior at1",add(add(Jlead,Jlin),Jconst)],["V seam",sub(eval1(yin),eval1(pOut))]];
for(const [name,v] of scalarChecks)if(v[0]<=0n)throw Error(name);
const output={scalarChecks:scalarChecks.map(([n,v])=>[n,v[0].toString()]),X:X.map(v=>v.toString()),Y:Y.map(v=>v.toString()),tests,seam:[eval1(yin).map(v=>Number(v)/Number(S)),eval1(pOut).map(v=>Number(v)/Number(S))]};
text(output);

