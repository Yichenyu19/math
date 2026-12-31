"use strict";
// Exact rational checks, dimensions 5 and 6.
function verify56(){
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 class F{
  constructor(a=0,b=1){if(a instanceof F){this.a=a.a;this.b=a.b;return}a=BigInt(a);b=BigInt(b);const g=gcd(a,b)*(b<0n?-1n:1n);if(!b)throw Error("zero denominator");this.a=a/g;this.b=b/g}
  add(t){t=new F(t);return new F(this.a*t.b+t.a*this.b,this.b*t.b)}
  mul(t){t=new F(t);return new F(this.a*t.a,this.b*t.b)}
  inv(){return new F(this.b,this.a)}
  neg(){return this.mul(-1)}
  pow(j){return new F(this.a**BigInt(j),this.b**BigInt(j))}
  lt(t){t=new F(t);return this.a*t.b<t.a*this.b}
  str(){return this.a+"/"+this.b}
  f(){return Number(this.a)/Number(this.b)}
 }
 const q=(a,b)=>new F(a,b);
 const add=(p,r)=>Array.from({length:Math.max(p.length,r.length)},(_,i)=>(p[i]??q(0)).add(r[i]??0));
 const sc=(p,c)=>p.map(a=>a.mul(c));
 const mul=(p,r)=>p.reduce((s,a,i)=>add(s,[...Array(i).fill(q(0)),...sc(r,a)]),[]);
 const pow=(p,n)=>n?mul(p,pow(p,n-1)):[q(1)];
 const cho=(n,j)=>j?cho(n-1,j-1)*BigInt(n)/BigInt(j):1n;
 const T=q(43,200),oneMinus=q(1).add(T.neg());
 const C5=oneMinus.pow(5).inv().add(-1).add(T.mul(-5)).mul(T.pow(2).inv());
 const S5=oneMinus.pow(5).inv().add(-1).mul(T.inv());
 const lin=C5.mul(2).add(S5.pow(2).mul(q(3,35))).mul(q(1,15));
 const quad=C5.mul(q(1,15)).pow(2);
 if(!lin.lt(q(4377,1000))||!quad.lt(15))throw Error("dimension 5 failed");
 console.log(JSON.stringify({s:5,linear:lin.f(),quadratic:quad.f(),exactLinear:lin.str(),exactQuadratic:quad.str(),status:"PASS"}));
 const Z6=pow([q(1),q(-1)],6),F6=add([q(1)],mul([q(4),q(-6)],Z6)),G=add([q(1)],sc(Z6,q(-1)));
 const P=add(pow([q(1),q(-1)],12),sc(mul(pow([q(1),q(0),q(-3)],6),add(sc(pow(F6,2),q(1,25)),sc(pow(G,2),q(1,30)))),q(-1)));
 if(P[0].a!==0n||P[1].a!==0n)throw Error("P is not divisible by t^2");
 const Qp=P.slice(2);if(Qp.length!==25)throw Error("unexpected degree");
 const B=[];for(let j=0;j<=24;j++){let v=q(0);for(let i=0;i<=j;i++)v=v.add(Qp[i].mul(T.pow(i)).mul(q(cho(j,i),cho(24,i))));B.push(v)}
 const mn=B.reduce((a,b)=>a.lt(b)?a:b);
 if(!B.every(v=>q(68,1000).lt(v)))throw Error("Bernstein certificate failed");
 const C6=oneMinus.pow(6).inv().add(-1).add(T.mul(-6)).mul(T.pow(2).inv());
 const S6=oneMinus.pow(6).inv().add(-1).mul(T.inv());
 const c=C6.mul(q(1,15)),d=S6.pow(2).mul(q(1,90)),E0=T.pow(2).mul(3);
 const N0=c.mul(2).add(d).add(-6),N1=c.pow(2).mul(2).add(c.mul(-14)).add(d.mul(-7)),N2=c.pow(2).mul(-8);
 const NE0=N0.add(N1.mul(E0)).add(N2.mul(E0.pow(2)));
 if(!N1.lt(0)||!N2.lt(0)||!NE0.lt(0))throw Error("dimension 6 derivative failed");
 console.log(JSON.stringify({s:6,degree:24,bernsteinCount:B.length,minBernsteinExact:mn.str(),minBernstein:mn.f(),E0:E0.str(),derivativeCoefficient1:N1.f(),derivativeCoefficient2:N2.f(),derivativeAtE0:NE0.f(),status:"PASS"}));
}
// Exact outward-rounded integer interval checks, dimensions 7,8,9.
const D=10n**24n;
const R=(a,b=1)=>{const n=BigInt(a)*D,m=BigInt(b);return(n+m-1n)/m};
const M=(a,b)=>(a*b+D-1n)/D,ML=(a,b)=>a*b/D,Q=(a,b)=>(a*D+b-1n)/b,Sq=a=>M(a,a);
const sqrtfloor=n=>{if(n<2n)return n;let s=1n<<BigInt((n.toString(2).length+1)>>1),t=(s+n/s)>>1n;while(t<s){s=t;t=(s+n/s)>>1n}return s};
const Rt=a=>{const n=a*D,s=sqrtfloor(n);return s*s===n?s:s+1n},min=(...a)=>a.reduce((p,c)=>p<c?p:c);
const ur=s=>Q(D-ML(s,s),D+ML(s,s)),vr=s=>min(D,Q(2n*s,D+ML(s,s)));
const sqrt2=Rt(R(2)),c31=Rt(R(1,3150)),c32=Rt(R(18,18375)),c33=Rt(R(1,6125));
const dd1=Rt(R(1,150)),dd2=Rt(R(8,525)),dd3=Rt(R(1,175));
const m41=R(1,150),m42=Rt(R(8,15**3*286)),m43=R(64,4375),m44=Rt(R(32,15*35**2*5)),m45=R(1,175);
const c41=Rt(R(2,15*63)),c42=Rt(R(2,35**2));
const c341=Rt(R(9*8,32*15**3)),c342=Rt(R(1,100*143)),c343=M(Rt(R(9,15)),R(1,35)+R(1,125)),c344=Rt(R(2,35**2*5));
const u0=R(1,35),u1=R(1,15)-D/35n;
function verify(s){
 const C=Array(41).fill(1n);for(let j=1;j<C.length;j++)C[j]=C[j-1]*BigInt(j+s-1)/BigInt(j);
 const alpha=C[2],beta=C[3],bs=Rt(R(s*s,15)),bs8=Rt(R(s*s,63)),lam4=s===7?R(5,21):s===8?R(3,10):R(35,99),lam8=s===9?R(7,1287):0n;
 const Rem=(t,j)=>{let a=Q(R(C[28]),R(7,10));for(let k=27;k>=j;k--)a=R(C[k])+M(t,a);return a};
 const FLower=x=>{const E=ML(x,x);let z=BigInt(s)*D,p=D;for(let j=2;j<=28;j++){p=ML(p,E);z+=C[j]*p}return z};
 const evalBox=B=>{
  const [xlo,x,ylo,y]=B,u=ur(ylo),v=vr(y),u2=Sq(u),v2=Sq(v),u3=M(u2,u),v3=M(v2,v),u4=Sq(u2),v4=Sq(v2),uv2=M(u,v2),u2v=M(u2,v);
  const U=u0+M(u1,u2),C3=M(c31,u2v)+M(c32,uv2)+M(c33,v3),t=min(R(215,1000),M(R(578,1000),x)),S=Rem(t,1),r4=Rem(t,4),E=Sq(x);
  if(s===7){const D4=M(dd1,u2)+M(dd2,M(u,v))+M(dd3,v2),L=alpha*U+beta*M(C3,x)+M(M(r4,Sq(D4)),E);return FLower(xlo)-(2n*L+M(lam4,M(Sq(S),U))+M(E,Sq(L)))}
  const M4=M(m41,u4)+M(m42,M(u3,v))+M(m43,M(u2,v2))+M(m44,M(u,v3))+M(m45,v4);
  const C4=M(c41,M(u,v))+M(c42,v2),C34=M(c341,u3)+M(c342,u2v)+M(c343,uv2)+M(c344,v3);
  const L=alpha*U+beta*M(C3,x)+M(M(r4,M4),E),base=M(bs,u);
  const B4=base+alpha*M(C4,x)+M(M(Rem(t,3),Rt(2n*M(M4,U))),E);
  const B4p=base+alpha*M(C4,x)+beta*M(C34,E)+M(M(M(M(sqrt2,r4),M4),E),x);
  const B8=M(bs8,v)+M(M(Rem(t,2),Rt(M4)),x),cap=M(Sq(S),U);
  return FLower(xlo)-(2n*L+M(lam4,min(Sq(B4),Sq(B4p),cap))+M(lam8,min(Sq(B8),cap))+M(E,Sq(L)))
 };
 const root=[0n,R(3,5),0n,D],stack=[{B:root,depth:0,gap:evalBox(root)}];let leaves=0,comparisons=0,deep=0,gmin=10n**36n,internal=0;
 while(stack.length){const{B,depth,gap}=stack.pop();if(gap>0n){leaves++;deep=Math.max(deep,depth);gmin=min(gmin,gap);continue}if(depth>35)throw Error("max depth");
  let best=null;for(let k=0;k<4;k+=2){const mid=(B[k]+B[k+1])/2n;if(mid===B[k]||mid===B[k+1])continue;const L=B.slice(),H=B.slice();L[k+1]=mid;H[k]=mid;const gl=evalBox(L),gh=evalBox(H),q=min(gl,gh);comparisons+=2;if(best===null||q>best.q)best={L,H,gl,gh,q}}
  if(best===null)throw Error("unsplittable");stack.push({B:best.L,depth:depth+1,gap:best.gl},{B:best.H,depth:depth+1,gap:best.gh});internal++;
 }
 if(gmin<=0n||internal!==leaves-1||comparisons!==4*internal)throw Error("certificate inconsistency");
 const expected={7:[531,2120,17,"629620201107911081293"],8:[105,416,9,"122778827956605565788789"],9:[1344,5372,16,"160430195288180296619"]}[s];
 if(leaves!==expected[0]||comparisons!==expected[1]||deep!==expected[2]||gmin.toString()!==expected[3])throw Error("independent certificate differs");
 return{s,leaves,comparisons,depth:deep,internal,minNumerator:gmin.toString(),denominator:D.toString(),min:Number(gmin)/Number(D),status:"PASS"};
}
verify56();for(const s of [7,8,9])console.log(JSON.stringify(verify(s)));
