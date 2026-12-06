"use strict";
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


function trialEigen(a){const n=a.length;let x=a.map((_,i)=>(2*i+1-n)/n); for(let p=0;p<30;p++){const w=x.map((v,i)=>v*a[i]);let tw=0,tjw=0;for(let i=0;i<n;i++){tw+=w[i];tjw+=i*w[i];}let left=0;let y=a.map((v,i)=>{let r=-v*tjw/n**2;left+=w[i];tjw+=2*left-tw;return r;});const max=Math.max(...y.map(Math.abs));x=y.map((v,i)=>(v-y[n-1-i])/(2*max));}const w=x.map((v,i)=>v*a[i]),max=Math.max(...w.map(Math.abs));const t=w.map(v=>BigInt(Math.round(v/max*1e8))); for(let i=0;2*i<n;i++)t[n-1-i]=-t[i];if(n%2)t[(n-1)/2]=0n;return t;}
const U=1000000000n,W=100000000n,F=1000001n,G=1000000n;
function abs(x){return x<0n?-x:x;}
function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function ceil(x,y){return -floor(-x,y);}
function at(n){
 const N=BigInt(n),a=approximate(n),w=trialEigen(a.map(z=>Number(z)/1e9));
 const qs=[],corr=[],xs=[];let muLo=0n,muHi=0n,var2=0n,err=0n,odd=0n,num=0n,site=0n;
 for(let i=0;i<n;i++){
  const z=w[i],den=a[i]*W;
  const xl=floor(abs(z)*U*U*G,den*F),xh=ceil(abs(z)*U*U*F,den*G);
  const l=z<0n?-xh:xl,h=z<0n?-xl:xh;xs.push([l,h]);if(xh>site)site=xh;
  const ls=xl*xl,hs=xh*xh;muLo+=ls;muHi+=hs;
  const mid=178130n*U*U/1000000n,v=abs(ls-mid)>abs(hs-mid)?abs(ls-mid):abs(hs-mid);var2+=v*v;
  let g=0n;for(let j=0;j<n;j++){
   g-=BigInt(Math.abs(i-j))*w[j];
   const h=BigInt(Math.abs(n-1-i-j)-Math.abs(i-j))*a[i]*a[j];odd+=h*h;
  }
  num+=g*z;const d=N*N*W;
  const yl=g>=0n?floor(g*a[i]*G,d*F):floor(g*a[i]*F,d*G);
  const yh=g>=0n?ceil(g*a[i]*F,d*G):ceil(g*a[i]*G,d*F);
  const el=2n*yl-h,eh=2n*yh-l;err+=(abs(el)>abs(eh)?abs(el):abs(eh))**2n;
 }
 let smooth=0n,positive=0n,negative=0n;
 for(let d=0;d<n;d++){
  let g=0n,s=0n;for(let i=0;i<n;i++){
   if(i+d<n)g+=w[i]*w[i+d];
   let b=0n;if(i-d-1>=0)b+=w[i-d]-w[i-d-1];if(i+d+1<n)b+=w[i+d]-w[i+d+1];s+=b*b;
  }corr.push(g);
  if(d>0){if(s>smooth)smooth=s;const dz=g-corr[d-1];if(dz>positive)positive=dz;if(-dz>negative)negative=-dz;}
 }
 const tt=N*U*U;
 const checks={
  normalizedTrialMeanLower:muLo*1000000n>=178000n*tt, normalizedTrialMeanUpper:muHi*1000000n<=178500n*tt,
  normalizedTrialNumeratorLower:num*1000000n>=88950n*N**3n*W*W, normalizedTrialNumeratorUpper:num*1000000n<=89250n*N**3n*W*W,
  standardDeviation:var2*1000n**2n<=82n**2n*N*U**4n,
  maximumTrial:site*1000n<=517n*U,
  naturalResidual:err*1000000n**2n<=75n**2n*4n*N*U*U,
  naturalOddTrace:odd*F**4n*1000n<=257n*4n*N**4n*U**4n*G**4n && odd*G**4n*10000n>=2565n*4n*N**4n*U**4n*F**4n,
  correlationPositive:positive*1000n<=875n*W*W, correlationNegative:negative*1000n<=2550n*W*W,
  endpoint:abs(w[0])*1000n<=424n*W, smoothL2:smooth*N*1000n**2n<=3420n**2n*4n*W*W,
  symmetry:w.every((x,i)=>x===-w[n-1-i])
 };
 for(const [k,x] of Object.entries(checks))if(!x) throw Error(k+" at "+n);
 return {n,residualSquaredPico:String(ceil(err*1000000n**2n,4n*N*U**2n)),oddSquaredTraceMillionths:String(ceil(odd*F**4n*1000000n,4n*N**4n*U**4n*G**4n))};
}
function verify(lo,hi){const rows=[];for(let n=lo;n<=hi;n++)rows.push(at(n));return {orders:[lo,hi],naturalRayleighNumerator:[".088950",".089250"],naturalTrialMean:[".178000",".178500"],maximumStd:".082",maximumTrial:".517",naturalResidualCap:".000075",oddTraceInterval:[".2565",".257"],lagDifference:["-2.550",".875"],endpoint:".424",smoothNorm:"3.424",rows};}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));