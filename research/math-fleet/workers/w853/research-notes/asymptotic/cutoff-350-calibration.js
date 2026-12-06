"use strict";
const fs = require("fs");
function check(b,msg){ if(!b)throw new Error(msg); }
function gcd(x,y){ x=x<0n?-x:x; while(y){const r=x%y;x=y;y=r;} return x; }
function q(x,y=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;} const g=gcd(x,y);return [x/g,y/g];}
function add(a,b){a=q(a);b=q(b);return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(...xs){return xs.map(x=>q(x)).reduce((a,b)=>q(a[0]*b[0],a[1]*b[1]),q(1));}
function div(a,b){b=q(b);return mul(a,q(b[1],b[0]));}
function sub(a,b){return add(a,mul(-1,b));}
function le(a,b){return sub(a,b)[0]<=0n;}
function power(a,k){a=q(a);return q(a[0]**BigInt(k),a[1]**BigInt(k));}
function sqrtup(a){a=q(a);const base=1000000000n;let l=0n,h=base;
 while(h*h*a[1]<a[0]*base*base)h*=2n;
 while(h-l>1n){const y=(l+h)/2n;if(y*y*a[1]<a[0]*base*base)l=y;else h=y;}return q(h,base);}
function decimal(a){a=q(a);return Number((a[0]*1000000000n+a[1]-1n)/a[1])/1e9;}
const SCALE=1000000000n;
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}

function grams(a){
 const n=a.length,N=BigInt(n),T=N*SCALE*SCALE;
 function pref(f){const u=[0n];for(let i=0;i<n;i++)u.push(u[i]+f(a[i],BigInt(i)));return u;}
 const h=pref(x=>x),j=pref((x,i)=>x*i),u=pref(x=>x*x),v=pref((x,i)=>x*x*i),z=pref((x,i)=>x*x*i*i);
 const rows=a.map((x,k)=>{const i=BigInt(k);return x*(2n*(i*h[k]-j[k])+j[n]-i*h[n]);});
 const den=N*T;
 for(let i=0;i<n;i++){
  const err=rows[i]-den;check(a[i]===a[n-1-i]&&a[i]>=SCALE,"finite profile");
  check((err<0n?-err:err)*100000000n<=den,"residual");
 }
 const second=N*N*T*T-2n*T*rows.reduce((x,y)=>x+y,0n)+2n*(u[n]*z[n]-v[n]*v[n]);
 const table=Array.from({length:6},()=>Array(6).fill(0n));
 let fourth=0n;
 for(let k=0;k<n;k++){
  const K=BigInt(k),x=a[k],r=rows[k];
  const L=[1n,r,x,K*x,2n*x*(z[k]-K*v[k]),2n*x*(K*u[k]-v[k])],
    R=[N*T*T-T*r,-T,x*(z[n]-K*v[n]-2n*z[k]+2n*K*v[k]),x*(-v[n]+K*u[n]+2n*v[k]-2n*K*u[k]),x,K*x];
  let gram=0n,diag=0n;
  for(let i=0;i<6;i++){
   diag+=L[i]*R[i];for(let j=0;j<=i;j++){table[i][j]+=L[i]*L[j];gram+=(j===i?1n:2n)*R[i]*R[j]*table[i][j];}
  }
  fourth+=2n*gram-diag*diag;
 }
 return [q(second,N*N*T*T),q(fourth,N**4n*T**4n)];
}

function spatial(w){
 const n=w.length,N=BigInt(n),S=SCALE,wt=w.map(x=>x*x),cols=Array(n-1).fill(0n),
   A=wt.reduce((x,y)=>x+y,0n),C=wt.reduce((x,y,i)=>x+y*BigInt(2*i+1-n)**2n,0n);
 let gmin=10n**80n,gmax=0n,raw1=0n,raw2=0n,a4=0n;
 for(let i=0;i<n;i++){const s=BigInt(2*i+1-n),g=wt[i]*(A*s*s+C);
  if(g<gmin)gmin=g;if(g>gmax)gmax=g;a4+=wt[i]*wt[i];}
 for(let j=0;j<n-1;j++){let col=0n;for(let i=0;i<n;i++){
   const u=w[j+1]*BigInt(Math.abs(i-j-1))-w[j]*BigInt(Math.abs(i-j));col+=w[i]*(u<0n?-u:u);
  }cols[j]=col;}
 for(let d=0;d<n-1;d++){
  let a=0n,b=0n;const D=BigInt(d);
  for(let i=0;i+d+1<n;i++){const j=i+d,y=(D+1n)*w[j+1]-D*w[j];
   a+=wt[i]*w[j]*(y<0n?-y:y);b+=w[i]*w[j]*cols[j];}
  if(a>raw1)raw1=a;if(b>raw2)raw2=b;
 }
 const fac=q(1000001,1000000),f2=power(fac,2),eps=sub(f2,1),V=q(365,100),M=q(256,100);
 const D1=mul(f2,add(q(raw1,N*S**4n),mul(eps,2,N,power(M,2),V))),
   D2=mul(f2,add(q(raw2,N*N*S**4n),mul(eps,2,N,V,q(100000001,100000000))));
 const den=4n*N**3n*S**4n,lo=sub(div(q(gmin,den),power(fac,4)),1),hi=sub(mul(q(gmax,den),power(fac,4)),1);
 const mean4=mul(q(a4,N*S**4n),power(fac,4));
 check(le(q(161,1000),lo)&&le(hi,q(391,1000)),"centered natural diagonal");
 check(le(mean4,q(1642,100))&&le(D1,q(1646,100))&&le(D2,q(1095,100)),"weighted natural gradient");
 return {D1,D2,hi,lo,mean4};
}
function finiteFields(a) {
 // Use upper enclosures for both scales in the product and an absolute two-site error on each increment.
 let raw=0n;const U=1000000000n,E=1000001n,F=1000000n,n0=a.length,N0=BigInt(n0),mx=a.reduce((x,y)=>x>y?x:y);
 for(let d=0;d<n0;d++){let h=a[n0-1-d]*a[n0-1];for(let i=0;i+d+1<n0;i++){const v=a[i+d+1]-a[i+d];h+=a[i]*(v<0n?-v:v);}if(h>raw)raw=h;}
 const upperD3=add(mul(power(q(E,F),2),q(raw,U*U)),mul(2,N0,power(q(mx,U),2),q(E,F),sub(q(E,F),1)));
 check(le(upperD3,q(647,100)),"weighted band gradient including endpoint");

 const n=a.length,N=BigInt(n),factor=q(1000001,1000000),S=SCALE;
 const low=a.reduce((x,y)=>x<y?x:y),high=a.reduce((x,y)=>x>y?x:y);
 let jump=0n,sum2=0n,sum4=0n;
 for(let i=0;i<n;i++){sum2+=a[i]**2n;sum4+=a[i]**4n;if(i){const k=a[i]-a[i-1],w=k<0n?-k:k;if(w>jump)jump=w;}}
 const lo=div(q(low,S),factor),hi=mul(factor,q(high,S));
 const grad=mul(N,add(q(jump,S),mul(2,q(high,S),sub(factor,1))));
 check(le(q(10836,10000),lo)&&le(hi,q(2542,1000))&&le(mul(2,sub(hi,lo)),q(2917,1000))&&le(grad,q(3923,1000)),"scale interval, variation and increment");
 check(le(mul(factor,q(a[0],S)),q(1086,1000))&&le(mul(power(factor,2),q(sum2,N*S**2n)),q(3644,1000))&&le(mul(power(factor,4),q(sum4,N*S**4n)),q(1642,100)),"endpoint and scale moments");
 // Exact odd test on the sites; a_i is enclosed within factor of a[i]/S.
 const T=20n*N**5n,round=1000000000000n;let sum=0n,sumj=0n,num=0n,den=0n;
 for(let i=0;i<n;i++){const I=BigInt(i),t=2n*I+1n-N,z=20n*t*N**4n-38n*t**3n*N**2n+21n*t**5n;
   num-=2n*z*(I*sum-sumj);sum+=z;sumj+=I*z;const dd=T*T*a[i]**2n;
   den+=(z*z*S*S*round+dd-1n)/dd;
   check(10n*(z<0n?-z:z)<=3n*T,"odd test amplitude");
 }
 check(sum===0n&&le(q(754,100000),q(num,N**3n*T*T))&&le(mul(power(factor,2),q(den,N*round)),q(1546,100000)),"exact odd Rayleigh witness");
}
function verify(){
 let mins=[q(1),q(1)],maxs=[q(0),q(0)],D1=q(0),D2=q(0),H=q(0),four=q(0),L=q(1);
 for(let n=350;n<375;n++){
   const a=approximate(n),g=grams(a),sp=spatial(a);finiteFields(a);for(let j=0;j<2;j++){if(le(g[j],mins[j]))mins[j]=g[j];if(le(maxs[j],g[j]))maxs[j]=g[j];}
   if(le(D1,sp.D1))D1=sp.D1;if(le(D2,sp.D2))D2=sp.D2;if(le(H,sp.hi))H=sp.hi;if(le(sp.lo,L))L=sp.lo;if(le(four,sp.mean4))four=sp.mean4;
 }
 const scaleErr=mul(sub(power(q(1000001,1000000),2),1),q(100000001,100000000));
 const lows=mins.map((x,i)=>sub(x,mul(2*i+2,scaleErr))),highs=maxs.map((x,i)=>add(x,mul(2*i+2,scaleErr)));
 check(le(q(31087,100000),lows[0])&&le(highs[0],q(31091,100000))&&le(q(6519,100000),lows[1])&&le(highs[1],q(6523,100000)),"finite true moments");
 return {orders:[350,374],trueSecondTrace:[".31087",".31091"],trueFourthTrace:[".06519",".06523"],
 weightedEntryDerivativeUpper:decimal(D1),weightedColumnDerivativeUpper:decimal(D2),maximumFourthScaleMoment:decimal(four),
 centeredSquaredRowsBounds:[".161",".391"],maximumCenteredSquaredRow:decimal(H)};
}
module.exports={verify,approximate,grams};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
