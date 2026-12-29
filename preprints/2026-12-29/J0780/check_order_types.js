/*
Independent exact replay of the order-type enumeration. Node.js only.
All arithmetic values are integers of magnitude far less than 2^53.
The 6-vertex signed orbit is built from all 720 vertex permutations,
8 independent circle reversals, and 6 factor permutations. Independently
of canonicalization, every standardized cyclic tuple is assigned its
signed coefficient; any conflicting assignment aborts.
*/
'use strict';
const assert = require('node:assert/strict');
function perms(xs) {
  if(xs.length===0)return [[]];
  const out=[];
  for(let i=0;i<xs.length;i++)
    for(const p of perms(xs.filter((_,j)=>i!==j)))out.push([xs[i],...p]);
  return out;
}
function sign(p) {
  let inv=0;
  for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(p[i]>p[j])inv++;
  return inv%2?-1:1;
}
function normCircle(xs) {
  const k=xs.indexOf(0);
  assert(k>=0);
  return xs.slice(k).concat(xs.slice(0,k));
}
function key(circles) {
  return circles.map(x=>normCircle(x).slice(1).join('')).join('|');
}
const target=[[0,1,2,3,4,5],[0,1,3,5,2,4],[0,2,5,1,4,3]];
const pp6=perms([0,1,2,3,4,5]), pp3=perms([0,1,2]);
const orbit=new Map();
let orbitActions=0;
for(const p of pp6)for(let mask=0;mask<8;mask++)for(const q of pp3){
  let s=sign(p);
  for(let i=0;i<3;i++) if(mask&(1<<i)) s=-s;
  const circ=q.map(i=>{
    let v=target[i].map(j=>p[j]);
    if(mask&(1<<i))v=v.slice().reverse();
    return v;
  });
  let k=key(circ);
  if(orbit.has(k))assert.equal(orbit.get(k),s,'opposite-sign stabilizer');
  else orbit.set(k,s);
  orbitActions++;
}
assert.equal(orbit.get(key(target)),1);
assert.equal(orbitActions,34560);
const orVal=(z,a,b,c)=>{
  const r=z.map((_,i)=>z.indexOf(i));
  return (r[b]-r[a]+z.length)%z.length < (r[c]-r[a]+z.length)%z.length?1:-1;
};
function om(ordered,a,b) {
  // 0 is the reference. Inputs a,b are nonzero distinct labels.
  return ordered.indexOf(a)<ordered.indexOf(b)?1:-1;
}
const labels=[1,2,3,4,5,6];
const partitions=[];
for(let i=1;i<=6;i++)for(let j=i+1;j<=6;j++){
  const rest=labels.filter(x=>x!==i&&x!==j);
  for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
    const k=rest[a],l=rest[b];
    const rem=rest.filter(x=>x!==k&&x!==l);
    const p=[i,j,k,l,...rem];
    partitions.push([p,sign(p)]);
  }
}
assert.equal(partitions.length,90);
const orders=perms(labels).map(x=>[0,...x]);
const signs=orders.map(o=>{
  let row=new Int8Array(49);
  for(let i=1;i<=6;i++)for(let j=i+1;j<=6;j++)row[7*i+j]=om(o,i,j);
  return row;
});
const terms=partitions.map(([p,s])=>[s,7*p[2]+p[3],7*p[4]+p[5]]);
const id=[0,1,2,3,4,5,6];
const counts=new Map(), maxima=[];
const allPerm7=perms(id);
function directNumerator(circles) {
  // Literal signed 7! terms.
  let result=0;
  for(const p of allPerm7)
    result+=sign(p)*orVal(circles[0],p[0],p[1],p[2])*
      orVal(circles[1],p[2],p[3],p[4])*orVal(circles[2],p[4],p[5],p[6]);
  return result;
}
function scalarModel() {
  const basis=(i,a,b)=>{
    if(a===2*i+1&&b===2*i+2)return 1;
    if(b===2*i+1&&a===2*i+2)return -1;
    return 0;
  };
  const tri=(i,a,b,c)=>basis(i,b,c)-basis(i,a,c)+basis(i,a,b);
  let result=0;
  for(const p of allPerm7)
    result+=sign(p)*tri(0,p[0],p[1],p[2])*tri(1,p[2],p[3],p[4])*
      tri(2,p[4],p[5],p[6]);
  return result;
}
assert.equal(scalarModel(),56,'wedge scalar');
let total=0;
for(let i=0;i<orders.length;i++)for(let j=0;j<orders.length;j++){
  let sum=0;
  for(const [s,p,q] of terms)sum+=s*signs[i][p]*signs[j][q];
  const abs=Math.abs(sum);
  counts.set(abs,(counts.get(abs)||0)+1);
  if(abs===22)maxima.push({circles:[id,orders[i],orders[j]],numerator:sum});
  total++;
}
const frequency=[...counts].sort((a,b)=>a[0]-b[0]);
assert.equal(total,518400);
assert.deepEqual(frequency,[[2,329656],[6,142356],[10,37212],[14,8148],[18,1020],[22,8]]);
assert.equal(maxima.length,8);
function face(circles,j) {
  return circles.map(o=>o.filter(x=>x!==j).map(x=>x>j?x-1:x));
}
for(const row of maxima) {
  row.actualCupNumerator=directNumerator(row.circles);
  assert.equal(row.actualCupNumerator,56*row.numerator);
  row.faceB=[];
  row.signedFaceTerms=[];
  for(let j=0;j<7;j++){
    const b=orbit.get(key(face(row.circles,j)))||0;
    const term=Math.sign(row.numerator)*(j%2?-1:1)*b;
    assert.equal(term,-1);
    row.faceB.push(b);
    row.signedFaceTerms.push(term);
  }
}
const normalizedOrbit=new Map();
for(const [k,b] of orbit) if(k.startsWith('12345|'))normalizedOrbit.set(k,b);
const minKey=[...normalizedOrbit.keys()].sort()[0];
assert.equal(minKey,'12345|13524|25143');
assert.equal(normalizedOrbit.get(minKey),1);
console.log(JSON.stringify({
  orbitActions,distinctOrbitMembers:orbit.size,normalizedOrbitMembers:normalizedOrbit.size,
  minKey, minKeySign:normalizedOrbit.get(minKey), wedgeScalarNumerator:scalarModel(),
  wedgeTerms:partitions.length, orderPairs:total, frequency, maxima,
  correctedMaxBound:{scaledWedge:22*7, correction:-7*2, denominator:630,
    numerator:22*7-7*2, otherUpper:18*7+7*2},
  result:'PASS'
},null,2));
