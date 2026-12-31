"use strict";
const D=10n**24n;
const R=(a,b=1)=>{const n=BigInt(a)*D,m=BigInt(b);return (n+m-1n)/m;};
const M=(a,b)=>(a*b+D-1n)/D, ML=(a,b)=>a*b/D, Q=(a,b)=>(a*D+b-1n)/b, Sq=a=>M(a,a);
const sqrtfloor=n=>{if(n<2n)return n;let s=1n<<BigInt((n.toString(2).length+1)>>1),t=(s+n/s)>>1n;while(t<s){s=t;t=(s+n/s)>>1n;}return s;};
const Rt=a=>{const n=a*D,s=sqrtfloor(n);return s*s===n?s:s+1n;};
const min=(...a)=>a.reduce((p,c)=>p<c?p:c);
const alpha=Rt(R(2,15)),r4=R(122,10000),r8=R(8,1000),sqrt2=Rt(R(2)),br=Rt(R(1,5)),be=Rt(R(2,35)),ce=Rt(R(2,63)),ul=Rt(R(100,15));
const c3v1=Rt(R(9,504)),mc1=Rt(R(1,286)),DC1=Rt(R(1,63)),CA1=Rt(R(9,32)),CB1=Rt(R(9,2288)),CC1=Rt(R(9,2));
const cU=R(1,99),uU=R(1,15)-D/99n,bU=R(1,35)-D/99n,cC=R(1,63)-D/99n;
const C=Array.from({length:41},()=>1n);for(let i=1;i<C.length;i++)C[i]=C[i-1]*BigInt(i+9)/BigInt(i);
const Rem=(t,j)=>{let a=Q(R(C[28]),R(7,10));for(let k=27;k>=j;k--)a=R(C[k])+M(t,a);return a;};
const ur=s=>Q(D-ML(s,s),D+ML(s,s)),vr=s=>min(D,Q(2n*s,D+ML(s,s)));
const FLower=x=>{const E=ML(x,x);let s=10n*D,p=D;for(let j=2;j<=28;j++){p=ML(p,E);s+=C[j]*p;}return s;};
const evalBox=B=>{
 const [xlo,x,ylo,y,zlo,z,wlo,w]=B;
 const u=ur(ylo),v=vr(y),b=M(v,ur(zlo)),c=M(M(v,vr(z)),ur(wlo)),d=M(M(v,vr(z)),vr(w));
 const U=cU+M(uU,Sq(u))+M(bU,Sq(b))+M(cC,Sq(c)),G2=M(cU,Sq(v))+M(bU,Sq(b))+M(cC,Sq(c));
 const Ginf=min(M(br,v),M(be,b)+M(ce,c)+Q(d,R(3)));
 const a=M(alpha,u),a2=Sq(a),a3=M(a2,a),a4=Sq(a2),v2=Sq(v),m4=min(M(r4,v2),G2),m8=min(M(r8,v2),G2);
 const C3=M(M(c3v1,a2),c)+3n*M(a,m4)+M(Ginf,G2);
 const M4=M(R(3,8),a4)+M(M(mc1,a3),d)+3n*M(a2,G2+m8)+4n*M(M(a,Ginf),G2)+M(Sq(Ginf),G2);
 const C4=M(M(DC1,a),c)+M(sqrt2,m4);
 const C34=M(CA1,a3)+M(M(CB1,a2),d)+M(M(CC1,a),G2+m8)+M(M(sqrt2,Ginf),G2);
 const G8=Rt(M(R(1,63),Sq(c))+M(R(1,99),Sq(d)));
 const t=min(R(215,1000),M(R(578,1000),x),M(a+Ginf,x));
 const S=Rem(t,1),r2=Rem(t,2),r3=Rem(t,3),r_4=Rem(t,4),E=Sq(x);
 const L=55n*U+220n*M(C3,x)+M(M(r_4,M4),E),base=M(ul,u);
 const B4=base+55n*M(C4,x)+M(M(r3,Rt(2n*M(M4,U))),E);
 const B4p=base+55n*M(C4,x)+220n*M(C34,E)+M(M(M(M(sqrt2,r_4),M4),E),x);
 const B8=10n*G8+M(M(r2,Rt(M4)),x),cap=M(Sq(S),U);
 const LHS=2n*L+M(R(2,5),min(Sq(B4),Sq(B4p),cap))+M(R(1,70),min(Sq(B8),cap))+M(E,Sq(L));
 return FLower(xlo)-LHS;
};
const root=[R(1,100),R(3,5),0n,D,0n,D,0n,D],stack=[{B:root,depth:0,gap:evalBox(root)}];
let leaves=0,comparisons=0,deep=0,gmin=10n**36n,internal=0;
while(stack.length){
 const {B,depth,gap}=stack.pop();
 if(gap>0n){leaves++;deep=Math.max(deep,depth);gmin=min(gmin,gap);continue;}
 if(depth>35)throw Error("max depth");
 let best=null;
 for(let k=0;k<8;k+=2){const mid=(B[k]+B[k+1])/2n;if(mid===B[k]||mid===B[k+1])continue;const L=B.slice(),H=B.slice();L[k+1]=mid;H[k]=mid;const gl=evalBox(L),gh=evalBox(H),q=min(gl,gh);comparisons+=2;if(best===null||q>best.q)best={L,H,gl,gh,q};}
 if(best===null)throw Error("unsplittable");
 stack.push({B:best.L,depth:depth+1,gap:best.gl},{B:best.H,depth:depth+1,gap:best.gh});internal++;
}
if(gmin<=R(1,50000))throw Error("gap lower bound <= 2e-5");
if(leaves!==36704||comparisons!==293624||deep!==25||internal!==36703)throw Error("certificate counts changed");
console.log(JSON.stringify({leaves,comparisons,depth:deep,min:Number(gmin)/Number(D),minGapNumerator:gmin.toString(),fixedPointDenominator:D.toString(),internal,method:"outward fixed-point exact BigInt, geometric remainder upper, positive-series F lower"},null,2));
