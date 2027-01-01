const text = x => console.log(JSON.stringify(x));

const S=10n**15n, BI=BigInt;
function fl(a,b){let v=a/b;return a<0n&&a%b?v-1n:v}
function ce(a,b){return -fl(-a,b)}
function P(a,b=1){a=BI(a);b=BI(b);return [fl(a*S,b),ce(a*S,b)]}
const Z=P(0),ONE=P(1),PI=[3141592653589790n,3141592653589800n]
function plus(a,b){return[a[0]+b[0],a[1]+b[1]]}
function neg(a){return[-a[1],-a[0]]}
function minus(a,b){return plus(a,neg(b))}
function times(a,b){let c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let lo=c.reduce((x,y)=>x<y?x:y),hi=c.reduce((x,y)=>x>y?x:y);return[fl(lo,S),ce(hi,S)]}
function divideInt(a,b){b=BI(b);return[fl(a[0],b),ce(a[1],b)]}
function divide(a,b){if(b[0]<=0n)throw 1;return times(a,[fl(S*S,b[1]),ce(S*S,b[0])])}
function sq(a){return times(a,a)}
function sum(...xs){return xs.reduce(plus,Z)}
function clamp(a,lo,hi){return[a[0]<lo[0]?lo[0]:a[0],a[1]>hi[1]?hi[1]:a[1]]}
function trig(a,cos){let aa=sq(a),term=cos?ONE:a,v=term;for(let k=1;k<=25;k++){term=divideInt(times(term,aa),cos?(2*k-1)*(2*k):(2*k)*(2*k+1));v=plus(v,k%2?neg(term):term)}return[v[0]-1n,v[1]+1n]}
let cache=new Map();
function at(x){let h=cache.get(x);if(h)return h;
 let z=P(x,1048576),th=times(PI,z),si=trig(th,false),co=trig(divideInt(th,2),true),s2=trig(times(P(2),th),false);
 let m0=plus(z,divide(si,PI)),m1=minus(ONE,times(sq(co),co)),mr=minus(divideInt(z,4),divide(s2,times(P(8),PI)))
 h=[m0,m1,mr];cache.set(x,h);return h
}
function diff(l0,l1,r0,r1,comp){
 let a0=at(l0),a1=at(l1),b0=at(r0),b1=at(r1),maxs=[ONE,ONE,P(1,4)];
 return [0,1,2].map(i=>{let v=clamp([b0[i][0]-a1[i][1],b1[i][1]-a0[i][0]],Z,maxs[i]);return comp?minus(maxs[i],v):v})
}
function test(box,comp){
 let [z0,z1,l0,l1,r0,r1]=box;if(l0>r1)return true;
 let t=times(P(3,25),[P(z0,1048576)[0],P(z1,1048576)[1]]),q=plus(ONE,t),D=ONE,p=ONE;for(let j=1;j<=4;j++){p=times(p,q);D=plus(D,p)}
 let delta=times(t,D),[m0,m1,mr]=diff(l0,l1,r0,r1,comp),m2=sum(times(P(-1,5),m0),times(P(24,5),mr));
 let d0=plus(ONE,times(delta,m0)),d2=plus(ONE,times(delta,m2));if(d0[0]<=0n||d2[0]<=0n)return false
 let de=times(d0,d2),a=sum(times(P(2),m1),neg(m0),neg(m2)),b=minus(sq(m1),times(m0,m2)),num=sum(times(D,a),times(times(t,sq(D)),b))
 let ck=comp?plus(times(P(4,5),de),num):minus(times(P(4,5),de),num);return ck[0]>=0n
}
function verify(comp){let NN=1048576,stack=[[[0,NN,0,NN,0,NN],0]],nodes=0,leaves=0,depth=0;
 while(stack.length){let [b,k]=stack.pop();nodes++;depth=Math.max(depth,k);if(test(b,comp)){leaves++;continue}let ws=[b[1]-b[0],4*(b[3]-b[2]),4*(b[5]-b[4])],dim=ws.indexOf(Math.max(...ws));let x=b[2*dim],y=b[2*dim+1],m=(x+y)>>1;if(m===x||m===y)return{pass:false,nodes,leaves,depth};let c=b.slice(),d=b.slice();c[2*dim+1]=m;d[2*dim]=m;stack.push([c,k+1],[d,k+1]);if(nodes>2000000)return{pass:false,nodes,leaves,depth,cap:true}}
 return{pass:true,nodes,leaves,depth,cache:cache.size}
}
for(let comp of [false,true])text({comp,...verify(comp)})


function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a}
function rad(a,b){if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
function ra(a,b){return rad(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function rs(a,k){return rad(a[0]*BigInt(k),a[1])}
function atanBound(d){let a=[0n,1n];for(let k=0;k<=20;k++)a=ra(a,[k%2?-1n:1n,BigInt(2*k+1)*BigInt(d)**BigInt(2*k+1)]);return[ra(a,[-1n,43n*BigInt(d)**43n]),a]}
let [l5,h5]=atanBound(5),[l239,h239]=atanBound(239),lo=ra(rs(l5,16),rs(h239,-4)),hi=ra(rs(h5,16),rs(l239,-4))
text({piBound:lo[0]*S>=PI[0]*lo[1]&&hi[0]*S<=PI[1]*hi[1],trigRemainder:7n**51n*S<([...(Array(51).keys())].reduce((a,k)=>a*BigInt(k+1),1n))})

