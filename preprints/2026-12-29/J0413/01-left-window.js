// Exact BigInt interval replay; analytic guards appear in companion note. Run replayCarmelLeft().
// Radius endpoints are in billionths, phase x endpoints in millionths. Fixed-point scale is 1e22.
// Literal analytic bounds and exact arithmetic ancestors are credited in the proof companion.
const S=10n**22n,Z=[0n,0n],I=[S,S];
function floor(a,b){if(b<0n)return floor(-a,-b);return a>=0n?a/b:-((-a+b-1n)/b)}
function ceil(a,b){return -floor(-a,b)}
function R(a,b=1){a=BigInt(a);b=BigInt(b);return [floor(a*S,b),ceil(a*S,b)]}
function lo(a,b){return a<b?a:b}function hi(a,b){return a>b?a:b}
function add(a,b){return [a[0]+b[0],a[1]+b[1]]}
function sub(a,b){return [a[0]-b[1],a[1]-b[0]]}
function mul(a,b){let c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floor(c.reduce(lo),S),ceil(c.reduce(hi),S)]}
function div(a,b){if(b[0]<=0n)throw Error("division");let c=[floor(a[0]*S,b[0]),floor(a[0]*S,b[1]),floor(a[1]*S,b[0]),floor(a[1]*S,b[1])],d=[ceil(a[0]*S,b[0]),ceil(a[0]*S,b[1]),ceil(a[1]*S,b[0]),ceil(a[1]*S,b[1])];return[c.reduce(lo),d.reduce(hi)]}
function sq(a){return mul(a,a)}
function isqrt(a){if(a<0n)throw Error("sqrt");if(a===0n)return 0n;let z=1n<<BigInt((a.toString(2).length+1)>>1);for(;;){let n=(z+a/z)>>1n;if(n>=z)return z;z=n}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return[l,h*h===a[1]*S?h:h+1n]}
const Pi=[31415926535897932384626n,31415926535897932384627n];
function trigP(x,c){
 let t=c?I:[x,x],sum=t,w=mul([x,x],[x,x]);let n;
 for(n=1;n<=20;n++){
   t=div(mul(t,w),R(c?(2*n-1)*(2*n):(2*n)*(2*n+1)));
   sum=n%2?sub(sum,t):add(sum,t);
 }
 return [sum[0]-1n,sum[1]+1n];
}
function sinu(a){return [trigP(a[0],0)[0],trigP(a[1],0)[1]]}
function cosu(a){return [trigP(a[1],1)[0],trigP(a[0],1)[1]]}
const AS=[I];for(let j=1;j<=115;j++) AS.push(div(mul(AS.at(-1),R(2*j-1)),R(2*j)));
function asinP(x){
 if(x<0n||x>S)throw Error("asin");
 if(x>3n*S/4n){return sub(div(Pi,R(2)),asinu(sqrt(sub(I,sq([x,x])))))}
 let sum=[x,x],pow=[x,x],w=sq([x,x]);let j;
 for(j=1;j<=115;j++){pow=mul(pow,w);sum=add(sum,div(mul(pow,AS[j]),R(2*j+1)))}
 // On x <= .75 the omitted positive tail is <= .75^233/(1-.75^2) < 10^-27.
 return [sum[0],sum[1]+1n]
}
function asinu(a){return [asinP(a[0])[0],asinP(a[1])[1]]}
function validatePi(){
 function gcd(a,b){a=a<0n?-a:a;while(b!==0n){const t=a%b;a=b;b=t}return a}
 function rc(a,b){let g=gcd(a,b);return[a/g,b/g]}
 function ra(a,b){return rc(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
 function rs(a,b){return ra(a,[-b[0],b[1]])}
 function rm(a,b){return rc(a[0]*BigInt(b),a[1])}
 function atan(q){
   let s=[0n,1n],prev=s;
   for(let j=0;j<=26;j++){prev=s;s=ra(s,[j%2?-1n:1n,BigInt(2*j+1)*q**BigInt(2*j+1)])}
   return [prev,s];
 }
 const a=atan(5n),b=atan(239n),L=rs(rm(a[0],16),rm(b[1],4)),H=rs(rm(a[1],16),rm(b[0],4));
 if(L[0]*S<Pi[0]*L[1] || H[0]*S>Pi[1]*H[1])throw Error("invalid pi bracket");
}

const H=1000000n;
function rad(a,b){return [R(a,H)[0],R(b,H)[1]];}
function cube(a){return mul(sq(a),a);}
function crit(D){
 function c(d){
  let l=0n,h=S;
  const f=u=>8n*u*u*u+4n*d*u*u-3n*d*d*S;
  if(d===0n)return Z;
  if(f(h)<0n)throw Error("inflection bound");
  while(h-l>1n){const u=(l+h)/2n;if(f(u)<0n)l=u;else h=u;}
  return [l,h];
 }
 return [c(D[0])[0],c(D[1])[1]];
}
function band(l,h){
 const radR=[R(l,1000000000)[0],R(h,1000000000)[1]],D=sub(sq(radR),I),U=crit(D), rt=sqrt(U), vv=sqrt(sub(I,U)), dd=sqrt(add(D,U));
 const A=asinu(div(sqrt(D),radR)),B=sub(div(Pi,R(2)),A),
       G=asinu(div(dd,radR)),T=sub(G,A), xc=sub(I,div(T,B)),C=div(Pi,B),
       r3=div(sub(C,I),R(3)), zmax=div(sub(C,xc),R(3)),r5=div(C,R(5)),
       Delta=mul(R(4),sub(radR,I)), w=sub(add(D,mul(R(4),sq(U))),mul(R(2),U));
 const j=div(mul(vv,add(mul(R(2),U),D)),rt), k=div(mul(dd,w),mul(U,rt));
 const end=add(j,mul(k,T));
 const q=mul(R(4),sub(sub(mul(dd,rt),mul(j,T)),div(mul(k,sq(T)),R(2))));
 if(end[0]<=0n||add(q,Delta)[1]>=S||q[1]<=0n||
    add(zmax,r3)[1]>=S||mul(R(2),r5)[1]>=S||
    xc[0]<=R(7,10)[1]||
    mul(mul(R(2),B),xc)[0]<=div(mul(R(2),Pi),R(3))[1]||
    add(zmax,mul(R(45,100),r3))[1]>=R(7,10)[0]||
    add(r5,mul(R(45,100),r5))[1]>=R(7,10)[0])return null;
 return {radR,D,B,r3,zmax,r5,q,Delta,end};
}
function shiftDebt(x,lowCenter,highCenter,r){
 const dist=hi(0n,hi(lowCenter[0]-x[1],x[0]-highCenter[1]));
 const zlo=div([dist,dist],r)[0],w=sq([zlo,zlo])[0];
 if(w>=R(1,5)[1])return Z;
 const one=sub(I,[w,w]),five=sub(I,mul(R(5),[w,w]));
 return div(mul(R(105,16),mul(one,five)),cube(r));
}
function auditX(g,l,h,stats){
 const X=rad(l,h),t1=shiftDebt(X,g.r3,g.zmax,g.r3),t2=shiftDebt(X,g.r5,g.r5,g.r5),
       cost=add(mul(mul(R(3),[0n,g.q[1]]),t1),mul(mul(R(5),g.Delta),t2));
 if(cost[1]<=0n) return true;
 const y=mul(g.radR,sinu(mul(g.B,X))),u=sub(I,sq(y));
 if(u[0]>0n){
  const K=div(mul(R(4),mul(cube(g.B),y)),mul(sq(u),sqrt(u))),
        F=sub(add(mul(R(8),cube(u)),mul(R(4),mul(g.D,sq(u)))),mul(R(3),sq(g.D))),
        main=mul(K,F);
  if(main[0]>cost[1]+R(1,100)[0]){
   stats.xNodes++;
   const margin=main[0]-cost[1];if(margin<stats.margin)stats.margin=margin;
   return true;
  }
 }
 if(h-l<=125)return false;
 const m=Math.floor((l+h)/2);
 return auditX(g,l,m,stats)&&auditX(g,m,h,stats);
}
function replayCarmelLeft(){
 validatePi();
 const stats={bands:0,xNodes:0,margin:10n**28n,minWidth:1000000,maxq:0n};
 const stack=[[1000001000,1020000000]];
 while(stack.length){
  const [l,h]=stack.pop(),g=band(l,h),scratch={xNodes:0,margin:stats.margin};
  if(g&&auditX(g,0,700000,scratch)){
   stats.bands++;stats.xNodes+=scratch.xNodes;stats.margin=scratch.margin;
   stats.minWidth=Math.min(stats.minWidth,h-l);stats.maxq=hi(stats.maxq,g.q[1]);continue;
  }
  if(h-l<=1)throw Error("failed ["+l+","+h+"]");
  const m=Math.floor((l+h)/2);stack.push([m,h]);stack.push([l,m]);
 }
 return {...stats,margin:stats.margin.toString(),maxq:stats.maxq.toString()};
}

if (typeof require !== 'undefined' && require.main===module) console.log(JSON.stringify(replayCarmelLeft()));
