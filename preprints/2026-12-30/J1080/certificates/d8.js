const text = x => console.log(JSON.stringify(x,null,2));
const store = () => {};

const S=10n**400n;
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
const N=96, D=8; let dim=8;
function Bessel(X,l){let c=[O],p=O;for(let k=1;k<=N+1;k++){p=sc(mul(p,neg(X)),2,BigInt(k)*BigInt(2*k+2*l+dim-2));if(k<=N)c.push(p)}
// For k>=N+1 the weighted coefficient ratio for s<=D is <=1/100.
return {c,e:Array.from({length:D+1},(_,s)=>2n*norm(p)*2n**BigInt(N+1)*BigInt(N+2)**BigInt(s))}
}
function eval1(P){let r=Z;for(const a of P.c)r=add(r,a);return[r[0]-P.e[0],r[1]+P.e[0]]}
function sign(a){return a[0]>0n?1:a[1]<0n?-1:0}
function isolate(l,lo,hi){let L=BigInt(lo)*S,H=BigInt(hi)*S;let sl=sign(eval1(Bessel([L,L],l))),sh=sign(eval1(Bessel([H,H],l)));if(sl!==1||sh!==-1)throw Error("root bracket");for(let n=0;n<180;n++){let M=(L+H)/2n,sm=sign(eval1(Bessel([M,M],l)));if(sm===0)throw Error("unresolved root bracket "+n);if(sm===sl)L=M;else H=M;}return[L,H]}
function C(a){return {c:[a],e:Array(D+1).fill(0n)}}
function pn(P,s){let v=0n;for(let i=0;i<P.c.length;i++)v+=norm(P.c[i])*2n**BigInt(i)*BigInt(i+1)**BigInt(s);return v}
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

function divide(a,b){if(b[0]<=0n){if(b[1]<0n)return divide(neg(a),neg(b));throw Error("division interval zero")}
 const v=[fl(a[0]*S,b[0]),fl(a[0]*S,b[1]),fl(a[1]*S,b[0]),fl(a[1]*S,b[1])];
 const w=[ce(a[0]*S,b[0]),ce(a[0]*S,b[1]),ce(a[1]*S,b[0]),ce(a[1]*S,b[1])];return[min(v),max(w)]}
function powi(a,n){let r=O;for(let j=0;j<n;j++)r=mul(r,a);return r}
function evalAt(P,x){let y=Z;for(let j=P.c.length-1;j>=0;j--)y=add(mul(y,x),P.c[j]);return[y[0]-P.e[0],y[1]+P.e[0]]}
function bern(P,lo,hi){
 if(P.e.length<1)throw Error("error missing");
 let cap=140,eps=P.e[0];for(let i=cap+1;i<P.c.length;i++)eps+=norm(P.c[i])*2n**BigInt(i);
 let a=[Z],dx=sub(hi,lo),m=Math.min(cap,P.c.length-1);
 for(let i=m;i>=0;i--){let b=Array(a.length+1).fill(Z);for(let j=0;j<a.length;j++){b[j]=add(b[j],mul(lo,a[j]));b[j+1]=add(b[j+1],mul(dx,a[j]))}b[0]=add(b[0],P.c[i]);a=b}
 // discard harmless extra leading coefficient (identically zero)
 a.pop();const n=a.length-1,b=[];
 for(let k=0;k<=n;k++){let x=Z;for(let i=0;i<=k;i++)x=add(x,sc(a[i],bin(k,i),bin(n,i)));b.push(x)}
 return {b,eps}
}
function halves(b){const n=b.length-1,L=[b[0]],R=[b[n]];let cur=b;for(let j=1;j<=n;j++){let next=[];for(let i=0;i<cur.length-1;i++)next.push(sc(add(cur[i],cur[i+1]),1,2));cur=next;L.push(cur[0]);R.push(cur[cur.length-1]);}return [L,R.reverse()]}
function certPs(Ps,name,lo=Z,hi=O){
 const data=Ps.map(P=>bern(P,lo,hi));let nodes=0,maxDepth=0,lower=null;
 function dfs(bs,d,x0,x1){nodes++;maxDepth=Math.max(maxDepth,d);let v=max(bs.map((b,i)=>min(b.map(x=>x[0]))-data[i].eps));if(v>0n){lower=lower===null||v<lower?v:lower;return}
 if(d>=24)throw Error(name+" depth "+d+" range "+x0+","+x1+" min "+v.toString());
 const subs=bs.map(halves);dfs(subs.map(x=>x[0]),d+1,x0,(x0+x1)/2);dfs(subs.map(x=>x[1]),d+1,(x0+x1)/2,x1)}
 dfs(data.map(x=>x.b),0,0,1);return {name,nodes,maxDepth,lowerInteger:lower.toString(),tailIntegers:data.map(x=>x.eps.toString()),diagnostic:Number(lower.toString().slice(0,16))*10**(lower.toString().length-16-400)}
}
let tests=[],scalar=[];
const ck=(P,name,lo=Z,hi=O)=>tests.push(certPs([P],name,lo,hi));
function signTest(name,a){if(a[0]<=0n)throw Error("scalar "+name+" "+Number(a[0])/Number(S));scalar.push([name,a[0].toString()])}
const d=8,c1=7,c4=40,q=I(13,40),th=C(q),Tr=I(28,25),TP=C(Tr),T2=I(2),R=[I(1058,1000)[0],I(1059,1000)[1]],sr=divide(O,R);
signTest('R lower sqrt',sub(Tr,sqI(I(1058,1000))));signTest('R upper sqrt',sub(sqI(I(1059,1000)),Tr));
signTest('s upper range',sub(mul(sqI(I(945,1000)),Tr),O));signTest('s lower range',sub(O,sc(sqI(I(707,1000)),2)));
const X=isolate(0,10,11),Y=isolate(1,14,15),alpha2=sc(X,4),beta2=sc(Y,4),a=C(alpha2);
const P=[0,1,2,3].map(l=>Bessel(X,l)),A=div1mt(P[0]),B=div1mt(Bessel(Y,1));
const Ap=deriv(A),Bp=deriv(B),C0=div1mt(plus(times(A,B),scale(prod(t,minus(times(A,Bp),times(B,Ap))),2)));
const kA=C(eval1(sq(A))),kB=C(eval1(sq(B)));
ck(A,"A",Z,Tr);ck(B,"B",Z,Tr);ck(C0,"C0",Z,Tr);
const Wden=prod(kB,sq(A)),Wnum=prod(kA,t,sq(B)),PN=minus(Wden,Wnum),P2=div1mt(div1mt(PN)),Pth=plus(PN,times(th,Wden));
ck(P2,"p/(1-t)^2 numerator",Z,Tr);
const W0=divide(evalAt(Wnum,Tr),evalAt(Wden,Tr)),p0=sub(O,W0),pT=add(p0,q),eta0=mul(sub(O,Tr),divide(evalAt(C0,Tr),mul(evalAt(A,Tr),evalAt(B,Tr))));
const zeta0=sub(divide(sc(Tr,2),sub(O,Tr)),divide(mul(sc(Tr,2),evalAt(Ap,Tr)),evalAt(A,Tr)));
const dEff=sub(mul(W0,beta2),alpha2),a0=sub(dEff,mul(q,alpha2));
signTest("p0 positive",p0);signTest("W0 positive",W0);signTest("eta0 negative",neg(eta0));signTest("R0 outer",sub(mul(dEff,Tr),sc(W0,c1)));
for(let l=1;l<=3;l++){
 const Zl=P[l];ck(Zl,"P"+l,Z,Tr);
 const G=minus(times(C0,plus(prod(mt,plus(scale(times(A,Zl),l),scale(prod(t,A,deriv(Zl)),2),scale(prod(t,Ap,Zl),-2))),scale(prod(t,A,Zl),2))),scale(prod(sq(A),B,Zl),l));
 ck(divt(G),"G"+l+"/t",Z,Tr);
 const L=add(I(l),divide(mul(sc(Tr,2),evalAt(deriv(Zl),Tr)),evalAt(Zl,Tr)));
 signTest("F"+l+" seam",sub(mul(p0,L),mul(W0,eta0)));
 signTest("F"+l+" exterior",add(sub(mul(dEff,Tr),sc(W0,c1+2*l)),sc(p0,l*(l+d-2))));
}
const Yin=poly([1000000000,-4072897569,-1290602409,-506329299,-948470626,6408801352,-28974665098,85896926379,-161867069140,196448836875,-146054237855,59534983199,-10125022740],1000000000);
const Yj=scale(mt,12),cc=I(2957849098,1000000000),Qout=poly([-3499999994,1803909733,-609795947,857856334,-936452978,1276817256,-1616291072,1787426459,-1524247649,910164996,-331200035,54919139],1000000000);
const pout=plus(C(neg(cc)),times(t,Qout));
function Vnum(y,l){
 const inner=plus(C(I(l*(l+d-2))),scale(times(a,t),-1),scale(y,-(d-2)),scale(sq(y),-1),scale(times(t,deriv(y)),-2));
 const EtaY=times(C0,plus(scale(times(t,A),2),prod(mt,minus(times(A,y),scale(times(t,Ap),2)))));
 return plus(prod(Pth,sq(A),B,inner),scale(prod(Wnum,minus(EtaY,scale(times(sq(A),B),l))),2));
}
ck(divt(Vnum(Yin,1)),"V1 through continued annulus",Z,Tr);
ck(Vnum(Yj,0),"J annulus",O,Tr);
const vout=minus(plus(C(a0),times(C(sub(sc(pT,c1),sc(W0,c1+2))),sq(t))),times(C(pT),plus(scale(times(t,pout),d-1),sq(pout),scale(prod(sq(t),deriv(pout)),-1))));
ck(vout,"V1 exterior",Z,I(945,1000));
signTest("V1 seam",sub(mul(pT,sub(evalAt(Yin,Tr),divide(evalAt(pout,sr),sr))),mul(W0,eta0)));
signTest("V1 higher l",sub(sc(q,d+1),I(2)));
const jp=sub(a0,sc(pT,196,25));signTest("J exterior leading",jp);
signTest("J exterior at R",sub(add(mul(jp,Tr),mul(sc(pT,14*c1,5),R)),sc(W0,c1)));
signTest("J exterior seam",sub(mul(pT,add(evalAt(Yj,Tr),sc(R,14,5))),mul(W0,eta0)));
const innerH1=scale(prod(t,plus(one,mt,scale(sq(mt),7,5),scale(prod(mt,mt,mt),7,4),scale(sq(sq(mt)),1,2),scale(prod(mt,sq(sq(mt))),63,40))),1,4);
const contH1=scale(prod(t,plus(one,scale(mt,5,4),scale(sq(mt),11,4))),1,4);
function coupled(H1,name,lo,hi){
 const H=times(mt,H1),NH=minus(times(Pth,P2),scale(prod(sq(H1),sq(Wden)),4));
 ck(NH,name+" derivative margin",lo,hi);
 const TN=minus(times(plus(scale(Pth,c4-c1),scale(Wnum,2*c1)),P2),scale(prod(sq(H1),sq(Wden)),4*c4));
 ck(TN,name+" T positive",lo,hi);
 const CN=plus(Wnum,times(Wden,plus(scale(times(t,deriv(H)),2),prod(plus(C(I(d-2)),Yin),H),scale(times(t,H1),-2))),scale(prod(t,kB,A,Ap,H),2));
 const Cn1=div1mt(CN);
 const det=minus(times(NH,TN),scale(prod(sq(Cn1),P2,Pth),4));
 ck(det,name+" determinant",lo,hi);
}
coupled(innerH1,"coupled ball",Z,O);coupled(contH1,"coupled continued annulus",O,Tr);
const HT=evalAt(times(mt,contH1),Tr);
const Yu0=I(30),Yu=C(sc(powi(Tr,8),30)),pow16=poly([...Array(16).fill(0),1]),YuP=times(Yu,pow16);
signTest("real coupled seam",sub(mul(p0,sub(neg(zeta0),Yu0)),mul(W0,eta0)));
const Hs=times(C(divide(HT,sqI(sub(T2,Tr)))),sq(minus(scale(sq(t),2),one)));
function sqI(x){return mul(x,x)}
const t4=sq(sq(t)),t5=times(t,t4),t6=times(sq(t),t4),t8=sq(t4);
const CqS=plus(times(C(W0),t5),prod(t,minus(scale(Hs,4),times(t,deriv(Hs)))),prod(t,plus(C(I(d-2)),YuP),Hs),times(pout,Hs));
const As=minus(times(C(p0),t8),times(C(divide(I(4),pT)),sq(Hs)));
const Bs=minus(times(C(pT),t8),times(C(divide(I(4),p0)),sq(Hs)));
const RR=minus(C(dEff),times(sq(t),plus(C(sc(W0,c1)),times(C(p0),plus(scale(YuP,d-2-16),sq(YuP))))));
const DD=C(sub(sc(W0,2*c1),sc(pT,c1)));
const AR=plus(scale(As,c4),times(t6,RR)),BR=plus(scale(Bs,c4),times(t8,DD));
const Qs=minus(times(AR,BR),scale(prod(t6,sq(CqS)),4*c4));
const derivative=minus(plus(scale(times(As,Bs),2*c4),prod(As,t8,DD),prod(t6,RR,Bs)),scale(prod(t6,sq(CqS)),4));
const disc=minus(scale(prod(As,Bs,Qs),4),sq(derivative));
const slo=I(707,1000),shi=I(945,1000);
ck(As,"coupled exterior a",slo,shi);ck(Bs,"coupled exterior b",slo,shi);ck(RR,"coupled exterior intercept",slo,shi);ck(Qs,"coupled exterior Q(C4)",slo,shi);
tests.push(certPs([derivative,disc],"coupled exterior derivative OR discriminant",slo,shi));
signTest("far Yu <=1",sub(O,sc(powi(divide(Tr,T2),8),30)));
signTest("far coupled intercept",sub(sc(dEff,2),sc(W0,c1)));
signTest("far coupled determinant",sub(mul(sub(sc(dEff,2),sc(W0,c1)),pT),sc(sqI(W0),4)));
signTest("far coupled D",eval1(DD));
const output={dimension:d,X:X.map(x=>x.toString()),Y:Y.map(x=>x.toString()),tests,scalar};text(output);store("ppw8Output",output);

