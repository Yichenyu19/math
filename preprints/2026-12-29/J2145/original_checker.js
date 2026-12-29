// Exact reciprocal-density sign check; all enclosures are outward fixed-point intervals.
const Q=10n**650n;
const N=1795600267303545306215866393832783658512469021290560084526030291126535552185205616463444503016626355694836196433174825528474435787860716698973153908838557383783909030425855097727916359173255357153064510562197051209984581383874246951503226338392909142460838712110936262352203338394579n;
const P=2568241052673184691570010816577381753956104316499609050911604829749720277587672438933455305449321493419205220703563468973314219757241745668377140860189687497723639941237085814522830122956081614328855781792072169052362359243414980770829390478031390829973485291907089111137806258124092n;
const fl=(a,b)=>a/b-((a%b<0n)?1n:0n), ce=(a,b)=>-fl(-a,b);
const I=a=>[BigInt(a)*Q,BigInt(a)*Q];
const R=(a,b)=>[fl(BigInt(a)*Q,BigInt(b)),ce(BigInt(a)*Q,BigInt(b))];
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]];
const neg=x=>[-x[1],-x[0]];
const sub=(x,y)=>plus(x,neg(y));
const abs=x=>x<0n?-x:x;
function mul(x,y){
  const a=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];
  return [fl(a.reduce((a,b)=>a<b?a:b),Q),ce(a.reduce((a,b)=>a>b?a:b),Q)];
}
function div(x,y){if(y[0]<=0n)throw Error('div');return mul(x,[fl(Q*Q,y[1]),ce(Q*Q,y[0])]);}
function atan(q){
  let s=I(0); let qq=BigInt(q), v=qq;
  for(let k=0;k<500;k++,v*=qq*qq)s=plus(s,R(k%2===0?1:-1,BigInt(2*k+1)*v));
  let r=R(1,1001n*v)[1];return [s[0]-r,s[1]+r];
}
function tr(x, kind){
  let term=kind==='sin'?x:I(1),s=I(0),x2=neg(mul(x,x));
  for(let k=0;k<260;k++){
    s=plus(s,term);
    let den=kind==='cos'?(2*k+1)*(2*k+2):(2*k+2)*(2*k+3);
    term=div(mul(term,x2),I(den));
  }
  let r=abs(term[0])>abs(term[1])?abs(term[0]):abs(term[1]);
  return [s[0]-r,s[1]+r];
}
function assertInside(x,l,h,label){if(!(l[1]<x[0]&&x[1]<h[0])) throw Error(label);}
const pi=sub(mul(I(16),atan(5)),mul(I(4),atan(239)));
const tau=mul(pi,R(P,N)), a=div(tau,I(P)), C=tr(tau,'cos'), S=tr(tau,'sin');
const A=div(tr(a,'cos'),mul(tau,tr(a,'sinc')));
const f=mul(I(P*P),sub(mul(S,A),C));
const d=div(mul(C,mul(S,S)),I(8));
assertInside(tau,R(449,100),R(450,100),'tau');
assertInside(S,R(-977,1000),R(-975,1000),'sine');
assertInside(f,R(57,10000),R(58,10000),'f');
assertInside(d,R(-26,1000),R(-25,1000),'d');
if(P<10n**200n) throw Error('size');
console.log('PASS: 4.49<tau<4.50; -0.977<S<-0.975; .0057<p^2 F0<.0058; -.026<C S^2/8<-.025; p>10^200');
