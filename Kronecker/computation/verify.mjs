// 用移边条递推独立计算三阶 Kronecker 系数。只依赖 Node.js 标准库。
import { strict as assert } from 'node:assert';
import { createHash } from 'node:crypto';
import { writeFileSync, readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const input = [[10,10,0,0],[8,8,2,2],[6,6,4,4]];
const expected = [1,2,6,5,6,2,1];
const factorial = [1n];
for (let i=1;i<=44;i++) factorial.push(factorial[i-1]*BigInt(i));

function compute(h) {
  const n=20+4*h;
  const shapes=input.map(r=>r.map(x=>x+h));
  const beta=shapes.map(r=>r.map((x,i)=>x+3-i).reverse());
  for(const r of shapes) assert.equal(r.reduce((a,b)=>a+b,0),n);
  const cache=new Map(), transitions=new Map();
  const hash=createHash('sha256');
  let id=0, classes=0, mass=0n, numerator=0n, norms=[0n,0n,0n];

  // β 集按升序存放。向左移动 d 格，越过的珠数给出符号。
  function character(b,tail) {
    if(!tail) {
      assert.deepEqual(b,[0,1,2,3]);
      return 1n;
    }
    const code=b.reduce((s,x)=>32*s+x,0);
    const key=tail.id*1048576+code;
    assert.ok(Number.isSafeInteger(key) && b[3]<32);
    if(cache.has(key)) return cache.get(key);
    const d=tail.d, move=d*1048576+code;
    if(!transitions.has(move)) {
      const choices=[];
      for(let i=0;i<4;i++) {
        const to=b[i]-d;
        if(to<0||b.includes(to)) continue;
        const next=b.slice();
        next[i]=to;
        next.sort((x,y)=>x-y);
        choices.push([next,(i-next.indexOf(to))%2?-1n:1n]);
      }
      transitions.set(move,choices);
    }
    let value=0n;
    for(const [next,sign] of transitions.get(move))
      value+=sign*character(next,tail.next);
    cache.set(key,value);
    return value;
  }

  // 按非降序添加循环长度。z 是中心化子阶，链头总是最长循环。
  function partitions(left,minimum,tail,z,repeat,parity) {
    if(left===0) {
      classes++;
      assert.equal(factorial[n]%z,0n);
      const size=factorial[n]/z;
      mass+=size;
      const chi=beta.map(b=>character(b,tail));
      const term=size*parity*chi[0]*chi[1]*chi[2];
      numerator+=term;
      for(let j=0;j<3;j++) norms[j]+=size*chi[j]*chi[j];
      const parts=[];
      for(let u=tail;u;u=u.next) parts.push(u.d);
      hash.update([parts.join('.'),z,...chi,term].join(',')+'\n','utf8');
      return;
    }
    for(let d=minimum;d<=left;d++) {
      const mult=d===minimum ? repeat+1 : 1;
      partitions(left-d,d,{d,next:tail,id:++id},z*BigInt(d*mult),mult,d%2?parity:-parity);
    }
  }
  partitions(n,1,null,1n,0,1n);
  assert.equal(mass,factorial[n]);
  for(const v of norms) assert.equal(v,mass);
  assert.equal(numerator%mass,0n);
  const value=Number(numerator/mass);
  return {h,n,shapes,classes,factorial:String(mass),squaredNormSums:norms.map(String),
          numerator:String(numerator),value,traceSha256:hash.digest('hex')};
}
const results=expected.map((_,h)=>compute(h));
const values=results.map(r=>r.value);
assert.deepEqual(values,expected);
assert.ok(values[2]>values[3] && values[3]<values[4]);
const file=fileURLToPath(new URL('./certificate.json', import.meta.url));
if(process.argv[2]==='--create') {
  writeFileSync(file,JSON.stringify(results,null,2)+'\n',{encoding:'utf8',flag:'wx'});
} else {
  assert.deepEqual(results,JSON.parse(readFileSync(file,'utf8')));
}
console.log('h, n, conjugacy classes, multiplicity');
for(const x of results) console.log([x.h,x.n,x.classes,x.value].join(', '));
console.log('PASS. Exact class masses, all 21 character norms, integer sums and strict central dip.');

