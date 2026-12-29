/*
 * Fixed-cover re-verifier using only exact integer endpoint arithmetic.
 * Invoke: node certificate/verify.js certificate/cover.json
 * The only inputs from the cover are the integer partition endpoints, side and
 * quadrature grid size. Fresh enclosures are constructed from these inputs.
 */
"use strict";
const fs = require("node:fs");
const assert = require("node:assert/strict");
const Q = 1n << 80n, ONE = [Q,Q], ZERO = [0n,0n];
const min = (a,b) => a < b ? a : b;
const max = (a,b) => a > b ? a : b;
const abs = a => a < 0n ? -a : a;
function pointInt(n) { const v = BigInt(n)*Q; return [v,v]; }
function pointDyadic(n,d) {
  const num = BigInt(n)*Q, den = BigInt(d);
  assert.equal(num % den, 0n);
  const x = num/den;
  return [x,x];
}
function asPoint(x) {return [x,x];}
function add(a,b){return [a[0]+b[0], a[1]+b[1]];}
function neg(a){return [-a[1], -a[0]];}
function sub(a,b){return add(a,neg(b));}
function mul(a,b){
  const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],s=a[1]*b[1];
  return [min(min(p,q),min(r,s)) >> 80n,
          -((-max(max(p,q),max(r,s))) >> 80n)];
}
function inv(a){
  assert(a[0]>0n);
  return [Q*Q/a[1], (Q*Q+a[0]-1n)/a[0]];
}
function sqrtFloor(n){
  assert(n>=0n);
  if(n<2n) return n;
  let x=1n<<BigInt((n.toString(2).length+1)>>1);
  for(;;){const y=(x+n/x)>>1n;if(y>=x) return x; x=y;}
}
function sqrt(a){
  assert(a[0]>=0n);
  const l=sqrtFloor(a[0]*Q), r=sqrtFloor(a[1]*Q);
  const u=r*r===a[1]*Q ? r : r+1n;
  assert(l*l<=a[0]*Q && u*u>=a[1]*Q);
  return [l,u];
}
function power(a,n){
  let ans=ONE;
  while(n>0){if(n%2===1)ans=mul(ans,a);n=Math.floor(n/2);if(n) a=mul(a,a);}
  return ans;
}

// First-order interval jets: coordinates 0,value; 1,derivative.
const jet = (x,d=ZERO)=>[x,d];
const ja=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])];
const jm=(a,b)=>[mul(a[0],b[0]),add(mul(a[0],b[1]),mul(a[1],b[0]))];
function ji(x){const v=inv(x[0]);return [v,neg(mul(x[1],mul(v,v)))];}
function js(x){const v=sqrt(x[0]);return [v,mul(x[1],inv(mul(pointInt(2),v)))];}
function powers(a,n){const p=[jet(ONE)];for(let i=1;i<=n;i++)p.push(jm(p[i-1],a));return p;}
function sums(p){const s=[p[0]];for(let k=1;k<p.length;k++)s.push(ja(s[k-1],p[k]));return s;}

function evaluate(a,x,side,dir) {
  const aJ=jet(a,dir==="a"?ONE:ZERO), xJ=jet(x,dir==="x"?ONE:ZERO);
  const xx=jm(xJ,xJ), f=ji(ja(jet(ONE),xx));
  const r=jm(side===0?ja(aJ,xx):ja(jet(ONE),jm(aJ,xx)),f);
  const u=jm(aJ,ji(r));
  // On the exact domain, 0 <= a/r <= 1. Only the value interval is narrowed.
  u[0]=[max(0n,u[0][0]),min(Q,u[0][1])];
  assert(u[0][0]<=u[0][1]);
  const ap=powers(aJ,7), up=powers(u,7), rp=powers(r,8);
  const S=sums(ap), U=sums(up);
  let D=jet(ZERO);
  for(let j=0;j<=6;j++)D=ja(D,jm(ap[j],U[6-j]));
  const B=ja(up[7],jm(S[6],r));
  const C=jm(jm(jet(pointInt(2)),f),jm(js(r),ji(js(jm(D,ja(S[7],B))))));
  const L=jm(C,B);
  return [L,jm(L,rp[8]),jm(jm(C,S[7]),rp[7])];
}

function integrate(a,n,mode,omitTiny=false) {
  const sums=[ZERO,ZERO,ZERO], step=pointDyadic(1,n)[0];
  if(omitTiny) {
    assert.equal(a[0],0n);
    assert.equal(a[1],Q/4096n);
    assert.equal(n%64,0);
    sums[0]=[0n,Q/512n];
    sums[1]=[0n,Q/524288n];
    sums[2]=[0n,Q/524288n];
  }
  for(let i=0;i<n;i++) {
    const l=BigInt(i)*step, u=l+step;
    const cell=[l,u], mid=asPoint((l+u)/2n);
    for(let side=0;side<2;side++){
      if(omitTiny && side===0 && i<n/64)continue;
      if(mode==="mid"){
        const ctr=evaluate(a,mid,side,"none");
        const box=evaluate(a,cell,side,"x");
        for(let k=0;k<3;k++){
          const err=mul(asPoint(box[k][1][1]-box[k][1][0]),pointDyadic(1,4*n))[1];
          sums[k]=add(sums[k],mul(add(ctr[k][0],[-err,err]),asPoint(step)));
        }
      }else{
        const j=evaluate(a,cell,side,mode==="a"?"a":"none");
        for(let k=0;k<3;k++)sums[k]=add(sums[k],mul(j[k][mode==="a"?1:0],asPoint(step)));
      }
    }
  }
  return sums;
}
const ratio=mul(pointInt(128),inv(pointInt(315)));
const cb=mul(power(pointDyadic(9,8),9),ratio);
const margin=add(ONE,pointDyadic(1,262144));

function criteria(f,side,d) {
  assert(f[0][0]>0n && f[1][0]>0n && f[2][0]>0n);
  const w=mul(f[2],sub(ONE,asPoint(d)));
  assert(w[0]>0n);
  const lower=power(w,side===0?8:9)[0];
  const upper=mul(margin,side===0?mul(f[0],power(f[1],7)):mul(cb,power(f[1],8)))[1];
  assert(lower>upper, "powered comparison");
  if(side===1){
    const feas=mul(sub(ONE,mul(pointInt(72),asPoint(d))),mul(ratio,power(f[0],9)))[0];
    assert(f[1][1]<feas, "half-ball feasibility");
    return [lower-upper,feas-f[1][1]];
  }
  return [lower-upper,null];
}
function discount(a) {
  const v=integrate(a,32,"value"), d=integrate(a,32,"a");
  const slope=sub(mul(d[1],inv(v[1])),mul(pointInt(9),mul(d[0],inv(v[0]))));
  const M=max(abs(slope[0]),abs(slope[1]));
  const h=(a[1]-a[0])/2n;
  return mul(mul(asPoint(M),asPoint(h)),inv(pointInt(72)))[1];
}
// All partition coordinates are integers on the fixed grid 2^-25.
function endpoint(m) {
  assert(Number.isSafeInteger(m) && m>=0 && m<=2**25);
  return BigInt(m)*(Q >> 25n);
}
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
assert.equal(data.gridDenominator,2**25);
const tiny=criteria(integrate([0n,Q/4096n],128,"mid",true),0,0n);
let prev=Q/4096n, cnt=[0,0], report=[];
const seam=47n*Q/64n;
let lowGap=[null,null], feasibilityGap=null, maxDiscount=0n;
for(let i=0;i<data.leaves.length;i++) {
  const [rawA,rawB,side,depth,n]=data.leaves[i], a=endpoint(rawA), b=endpoint(rawB);
  assert(a===prev && b>a && b<=Q);
  assert(side===0 ? b<=seam : side===1 && a>=seam);
  assert([128,256,512,1024].includes(n));
  const d=discount([a,b]);
  assert(d>=0n && 400n*d<Q);
  const m=(a+b)/2n, f=integrate(asPoint(m),n,"mid");
  const [gap,fit]=criteria(f,side,d);
  cnt[side]++;
  lowGap[side]=lowGap[side]===null?gap:min(lowGap[side],gap);
  if(fit!==null)feasibilityGap=feasibilityGap===null?fit:min(feasibilityGap,fit);
  maxDiscount=max(maxDiscount,d);
  report.push({endpointGrid:[String(a/(Q>>25n)), String(b/(Q>>25n))],side,n,discountUnits:String(d),signGapUnits:String(gap),fitGapUnits:fit===null?null:String(fit)});
  prev=b;
}
assert(prev===Q);
assert(cnt[0]===148 && cnt[1]===64);
console.log(JSON.stringify({status:"PASS",arithmetic:"exact integer endpoints / 2^80",cells:cnt,cornerSignGapUnits:String(tiny[0]),minSignGapUnits:lowGap.map(String),minFitGapUnits:String(feasibilityGap),maxDiscountUnits:String(maxDiscount),leaves:report},null,2));
