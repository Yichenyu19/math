

class Q {constructor(a,b=1n){this.a=BigInt(a);this.b=BigInt(b);} add(o){return new Q(this.a*o.b+o.a*this.b,this.b*o.b);} sub(o){return new Q(this.a*o.b-o.a*this.b,this.b*o.b);} mul(o){return new Q(this.a*o.a,this.b*o.b);} div(o){return new Q(this.a*o.b,this.b*o.a);} pow(n){return new Q(this.a**BigInt(n),this.b**BigInt(n));} gt(o){return this.a*o.b>o.a*this.b;} }
const q=(a,b=1)=>new Q(a,b);
const p=q(8,15),d=q(56,125),u=q(707106,1000000), rt=q(1732051,1000000);
const nums=[9002,8912,8797,8650,8459,8202,7849,7342,6565];
const chk=(t)=>{if(!t)throw Error("rational test failed")};
chk(q(1,2).gt(u.pow(2)));chk(rt.pow(2).gt(q(3)));
const volume=q(106,333).add(d.mul(rt).div(q(2)));
chk(q(70630,100000).gt(volume));chk(u.gt(q(70630,100000)));
for(let j=0;j<=8;j++){
 const X=q(355*(8+j),113*48);
 const c=q(1).sub(X.pow(2).div(q(2))).add(X.pow(4).div(q(24))).sub(X.pow(6).div(q(720)));
 const r=q(nums[j],10000);
 chk(c.gt(q(0)));
 chk(q(2).mul(c.pow(2)).mul(q(1).sub(r.pow(2))).gt(p.pow(2)));
}
const trap=q(nums[0]+nums[8]+2*nums.slice(1,8).reduce((a,b)=>a+b,0),160000);
const low=p.mul(u).add(trap.div(q(3))).add(d.mul(q(nums[0]+nums[8],20000)));
chk(low.gt(q(10008,10000))); 

