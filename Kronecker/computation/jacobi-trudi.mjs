// 第二条复算路线。使用 Jacobi–Trudi 行列式和置换模，不使用移边条。
// 仅用 Node.js 标准库。七组计算结束后才读取第一条路线生成的证书。
import {strict as assert} from 'node:assert';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

const fac = [1n];
for (let i=1; i<=44; ++i) fac.push(fac[i-1]*BigInt(i));
const sum = a => a.reduce((x,y)=>x+y,0);
const descending = (a,b) => b-a;

// 按字典序依次生成非降分拆。先增大倒数第二项，再尽可能重复该数。
function* partitions(n) {
  let a=Array(n).fill(1);
  for (;;) {
    yield a;
    if (a.length===1) break;
    const last=a.pop(), prev=a.pop();
    let tail=last+prev;
    const next=prev+1;
    while (tail>=2*next) {
      a.push(next);
      tail-=next;
    }
    a.push(tail);
  }
}

function* permutations(a) {
  if (!a.length) { yield [[],1n]; return; }
  for (let i=0; i<a.length; ++i) {
    const rest=[...a.slice(0,i),...a.slice(i+1)];
    for (const [p,sign] of permutations(rest))
      yield [[a[i],...p],i%2===0 ? sign : -sign];
  }
}

// s_shape = det(h_(shape_i - i + j))。每个乘积给出有序分块的置换特征标。
function determinant(shape) {
  const grouped=new Map();
  for (const [perm,sign] of permutations([0,1,2,3])) {
    const caps=shape.map((x,i)=>x-i+perm[i]).sort(descending);
    if (caps[3]<0) continue;
    assert.equal(sum(caps),sum(shape));
    const key=caps.join('.');
    const prev=grouped.get(key)?.[0]??0n;
    grouped.set(key,[prev+sign,caps]);
  }
  return [...grouped.values()].filter(([s])=>s!==0n);
}

function compute(h) {
  const rows = [0,2,4].map(f=>[
    ...Array(f+h).fill(4),...Array(10-2*f).fill(2)
  ]);
  const n=sum(rows[0]);
  assert.ok(rows.every(r=>sum(r)===n));
  const shapes=rows.map(r=>[1,2,3,4].map(j=>r.filter(l=>l>=j).length));
  const specs=shapes.map(determinant);
  let mass=0n, numerator=0n, classes=0;
  const norms=[0n,0n,0n];
  const trace=createHash('sha256');
  const table=new Map(), ids=new Map();
  // 按最大循环递归，把各个循环作为可区分对象放进四个有标号的盒子。
  // 只对当前容量排序以合并相同子问题，等容量的选择保留其重数。
  function fixed(parts, tags, k, caps) {
    if (k===0) return 1n;
    const d=parts[k-1];
    if (d>caps[0]) return 0n;
    if (caps[1]===0) return 1n;
    if (d===parts[0]) {
      let divisor=1n;
      for (const x of caps) {
        if (x%d!==0) return 0n;
        divisor*=fac[x/d];
      }
      return fac[k]/divisor;
    }
    const key=tags[k]*1048576+caps[0]*32768+caps[1]*1024+caps[2]*32+caps[3];
    assert.ok(caps[0]<32 && Number.isSafeInteger(key));
    const cached=table.get(key);
    if (cached!==undefined) return cached;
    let ans=0n;
    for (let i=0; i<4 && caps[i]>=d;) {
      let j=i+1;
      while (j<4 && caps[j]===caps[i]) j++;
      const a=caps.slice();
      a[i]-=d;
      a.sort(descending);
      ans+=BigInt(j-i)*fixed(parts,tags,k-1,a);
      i=j;
    }
    if (table.size>=1800000) table.clear();
    table.set(key,ans);
    return ans;
  }

  for (const parts of partitions(n)) {
    classes++;
    assert.equal(sum(parts),n);
    assert.ok(parts.every((x,i)=>x>0 && (!i || parts[i-1]<=x)));
    const m=Array(n+1).fill(0);
    const tags=[0];
    for (const d of parts) {
      m[d]++;
      const key=tags.at(-1)*64+d;
      if (!ids.has(key)) ids.set(key,ids.size+1);
      tags.push(ids.get(key));
    }
    let z=1n;
    for (let i=1; i<=n; ++i) if (m[i]) z*=fac[m[i]]*BigInt(i)**BigInt(m[i]);
    assert.equal(fac[n]%z,0n);
    const size=fac[n]/z;
    mass+=size;
    const chi=specs.map(spec=>spec.reduce((acc,[sgn,caps])=>
      acc+sgn*fixed(parts,tags,parts.length,caps),0n));
    const sign=(n-parts.length)%2===0 ? 1n : -1n;
    const term=chi.reduce((x,y)=>x*y,sign*size);
    numerator+=term;
    chi.forEach((x,i)=>norms[i]+=x*x*size);
    trace.update([parts.slice().reverse().join('.'),z,...chi,term].join(',')+'\n','utf8');
  }
  assert.equal(mass,fac[n]);
  assert.ok(norms.every(x=>x===mass));
  assert.equal(numerator%mass,0n);
  const value=Number(numerator/mass);
  assert.ok(Number.isSafeInteger(value));
  console.log('h =',h,'N =',n,'classes =',classes,'g =',value);
  return {h,n,shapes,classes,factorial:String(mass),squaredNormSums:norms.map(String),
    numerator:String(numerator),value,traceSha256:trace.digest('hex')};
}

const actual=Array.from({length:7},(_,h)=>compute(h));
const expected=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
assert.deepEqual(actual,expected);
console.log('PASS. Jacobi-Trudi totals and per-class trace hashes agree for all seven degrees.');

