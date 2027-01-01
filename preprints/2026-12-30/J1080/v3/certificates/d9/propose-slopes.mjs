function generate(l){
function F(n,z){let term=1,sum=1;for(let k=1;k<60;k++){term*=-z/(4*k*(n+k));sum+=term;}return sum;}
function root(n,lo,hi){for(let i=0;i<60;i++){let mid=(lo+hi)/2;if(F(n,mid*mid)>0)lo=mid;else hi=mid;}return (lo+hi)/2;}
const d=9,nu=d/2-1,a=root(nu,6,7)**2,b=root(nu+1,8,9)**2,D=b-a-(d-1);
function coeff(n,z){let c=[1];for(let k=1;k<51;k++)c[k]=-c[k-1]*z/(4*k*(n+k));return c}
function div1(c){let q=[],t=0;for(let i=c.length-1;i>=1;i--){t-=c[i];q[i-1]=t}return q}
function pval(c,s){let q=0;for(let i=c.length-1;i>=0;i--)q=q*s+c[i];return q}
function dp(c){return c.slice(1).map((v,i)=>v*(i+1))}
let A=div1(coeff(nu,a)),B=div1(coeff(nu+1,b)),A1=pval(A,1),B1=pval(B,1);
function vals(s){let av=pval(A,s),bv=pval(B,s),ap=pval(dp(A),s),bp=pval(dp(B),s);let w=s*(bv*A1/av/B1)**2;let η=1+2*s*(bp/bv-ap/av),ζ=2*s/(1-s)-2*s*ap/av;
return {w,p:1-w,η,ζ,L:l=>l-a*s/(2*(nu+l+1))*F(nu+l+1,a*s)/F(nu+l,a*s),G:l=>2*η*(l-a*s/(2*(nu+l+1))*F(nu+l+1,a*s)/F(nu+l,a*s)+ζ)}}

const theta=.301,q=27/8,K=150;
function ex(r){let x=r-1,Z=1+K*x*x,p=q*x*x/Z**2,dp=2*q*x*(1-K*x*x)/Z**3,ddp=2*q*(1-8*K*x*x+3*K*K*x**4)/Z**4,w=1-p,V=w*((b-a)-8/r**2)-ddp/2-dp*dp/(4*w)-4*dp/r;return{p,w,V:V*r*r}}
function vr(r){if(r<1){let {p,w,η,ζ}=vals(r*r);return{p,w,V:2*w*η*ζ}}return ex(r)}
function solve(a,b,c,f){let n=b.length,d=Array(n),x=Array(n);d[0]=b[0];x[0]=f[0];for(let i=1;i<n;i++){let t=a[i]/d[i-1];d[i]=b[i]-t*c[i-1];x[i]=f[i]-t*x[i-1]}x[n-1]/=d[n-1];for(let i=n-2;i>=0;i--)x[i]=(x[i]-c[i]*x[i+1])/d[i];return x}
function operator(l,h=.001,R=5){let c=l*(l+7),n=Math.round(R/h)-1,aa=[],ab=[],ac=[],ba=[],bb=[],bc=[],cc=[];
for(let i=0;i<n;i++){let r=(i+1)*h,{p,w,V}=vr(r),rl=r-h/2,rr=r+h/2,pl=vr(rl).p,pr=vr(rr).p,dL=rl**8/h**2,dR=rr**8/h**2,m=r**6;aa[i]=-pl*dL;ac[i]=-pr*dR;ab[i]=-aa[i]-ac[i]+m*(p*(c-a*r*r)+V);ba[i]=-(pl+theta)*dL;bc[i]=-(pr+theta)*dR;bb[i]=-ba[i]-bc[i]+m*((p+theta)*(c-a*r*r)+V+14*w);cc[i]=2*w*Math.sqrt(c)*m}
let f=Array.from({length:n},(_,i)=>Math.exp(-(((i+1)*h-1)**2)*10)),rho=0;let u;for(let z=0;z<60;z++){u=solve(aa,ab,ac,f.map((x,i)=>x*cc[i]));let v=solve(ba,bb,bc,u.map((x,i)=>x*cc[i]));rho=v.reduce((s,x,i)=>s+x*f[i],0)/f.reduce((s,x)=>s+x*x,0);let m=Math.max(...v);f=v.map(x=>x/m)}u=solve(aa,ab,ac,f.map((x,i)=>x*cc[i]));return {rho,u,z:f};}

 let hh=.0002,{rho,u,z}=operator(l,hh,6),slope=(arr,i,r)=>r*(Math.log(arr[i+1])-Math.log(arr[i-1]))/(2*hh);
 let U=[],V=[],J=[];for(let j=1500;j<=15000;){let r=j/5000,i=j-1;J.push(j);let ui=Math.abs(j-5000)<=2?slope(u,j<5000?4999-3:4999+3,j<5000?1-3*hh:1+3*hh):slope(u,i,r);U.push(Math.round(1e8*ui));let zv=j===5000?((3*Math.log(z[i])-4*Math.log(z[i-1])+Math.log(z[i-2]))+(-3*Math.log(z[i])+4*Math.log(z[i+1])-Math.log(z[i+2])))/(4*hh):slope(z,i,r);V.push(Math.round(1e8*(zv+.5*Math.max(0,r-1.5)**2)));j+=l>=42&&j>=4750&&j<5250?1:5;}
 let UL=Math.round(1e8*slope(u,4999-3,1-3*hh)),UR=Math.round(1e8*slope(u,4999+3,1+3*hh));return{U,V,J,UL,UR,rho};}

for(let l=5;l<=119;l++){let {U,V,J,UL,UR}=generate(l);console.log([l,J.length,UL,UR].join(' '));for(let i=0;i<J.length;i++){if(![J[i],U[i],V[i],UL,UR].every(Number.isSafeInteger))throw Error('invalid');console.log([J[i],U[i],V[i]].join(' '))}}
