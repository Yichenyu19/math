// MFX private exact Bessel certificate, no external dependencies.
// Run with Node.js. All decisions use exact integers/rational arithmetic.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function R(a,b=1n){if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g];}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(a,b){return R(a[0]*b[0],a[1]*b[1]);}
function div(a,b){return R(a[0]*b[1],a[1]*b[0]);}
function pow(a,k){let x=R(1n);for(let i=0;i<k;i++)x=mul(x,a);return x;}
function assert(ok,msg){if(!ok)throw Error(msg); console.log("PASS",msg);}
function F(nu,x,M){let s=div(mul(x,x),R(4n)),t=R(1n),z=t;for(let m=1;m<=M;m++){t=div(mul(t,R(-s[0],s[1])),mul(R(BigInt(m)),add(nu,R(BigInt(m)))));z=add(z,t);}return z;}
function check(nu,x,M,positive,msg){let s=div(mul(x,x),R(4n));let ratio=div(s,mul(R(2n),add(nu,R(2n))));assert(ratio[0]<ratio[1],"decreasing alternating magnitudes beyond term 1: "+msg);let q=F(nu,x,M);assert(positive?q[0]>0n:q[0]<0n,msg)}
// Primary strict inequalities
check(R(1n),R(383n,100n),9,true,"F_1(3.83²/4) positive lower bound");
check(R(2n),R(257n,50n),10,false,"F_2(5.14²/4) negative upper bound");
check(R(3n,2n),R(22467n,5000n),11,true,"F_3/2(4.4934²/4) positive lower bound");
check(R(5n,2n),R(11527n,2000n),12,false,"F_5/2(5.7635²/4) negative upper bound");
// Monotonicity certificates for lower first-root bounds
check(R(2n),R(383n,100n),3,true,"F_2 cubic at 3.83");
check(R(5n,2n),R(22467n,5000n),3,true,"F_5/2 cubic at 4.4934");
// Crude auxiliary comparison ground vs angular trial
check(R(1n),R(4n),8,false,"j_1<4");
check(R(2n),R(5n),9,true,"F_2(5²/4)>0");
check(R(3n),R(5n),3,true,"F_3 cubic at 5");
check(R(3n,2n),R(9n,2n),10,false,"j_3/2<4.5");
check(R(5n,2n),R(11n,2n),11,true,"F_5/2(5.5²/4)>0");
check(R(7n,2n),R(11n,2n),3,true,"F_7/2 cubic at 5.5");
// All cubics C_b(s)=1-s/b+s²/(2b(b+1))-s³/(6b(b+1)(b+2))
// have derivative -1/b times [1-s/(b+1)+s²/(2(b+1)(b+2))].
// Bracket minimum at s=b+2 equals b/(2(b+1))>0. Thus C_b decreases,
// and positivity at right endpoint gives positivity on whole interval.
let q4=add(mul(R(3n),pow(R(383n,100n),4)),mul(R(-8n,9n),pow(R(257n,50n),4)));
let q5=add(pow(R(22467n,5000n),10),mul(mul(R(-4n,9n),pow(R(5n,7n),5)),pow(R(11527n,2000n),10)));
assert(q4[0]>0n,"n=4 strict comparison");
assert(q5[0]>0n,"n=5 strict comparison");
