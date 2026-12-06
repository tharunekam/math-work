'use strict';
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a;}
function polyMul(f,g){const h=Array(f.length+g.length-1).fill(0n);
 for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)h[i+j]+=f[i]*g[j];return h;}
function evaluate(f,x){let y=0n;for(let i=f.length-1;i>=0;i--)y=y*x+f[i];return y;}
function resultant(f,g){
 const n=f.length-1,m=g.length-1,s=m+n;
 const A=Array.from({length:s},()=>Array(s).fill(0n));
 for(let i=0;i<m;i++)for(let j=0;j<=n;j++)A[i][i+j]=f[n-j];
 for(let i=0;i<n;i++)for(let j=0;j<=m;j++)A[m+i][i+j]=g[m-j];
 let previous=1n,sign=1n;
 for(let k=0;k<s-1;k++){
  let r=k;while(r<s&&A[r][k]===0n)r++;
  if(r===s)return 0n;
  if(r!==k){[A[r],A[k]]=[A[k],A[r]];sign=-sign;}
  const pivot=A[k][k];
  for(let i=k+1;i<s;i++)for(let j=k+1;j<s;j++){
   const num=pivot*A[i][j]-A[i][k]*A[k][j];
   if(num%previous)throw Error('non-integral Bareiss update');A[i][j]=num/previous;
  }
  previous=pivot;
 }
 return sign*A[s-1][s-1];
}
function run(){
 const polys=[[1,1],[-1,1],[0,2],[1,0,-1],[2,1,1],[-3,1,0,1],[1,-2,0,2],[0,0,5],[-2,3,1]].map(P=>P.map(BigInt));
 let resultants=0,nontrivialGcds=0,exactBoundTrials=0,exponentsChecked=0,exceptionalOrders=0;
 const orders=[];
 for(const P of polys){
  const square=polyMul(P,P),F=polyMul(square,square);F[0]+=1n;
  const L=1n+P.reduce((z,u)=>z+(u<0n?-u:u),0n)**4n;
  for(let t=1;t<=9;t++)for(let r=-3;r<=3;r++){
   const G=Array(t+1).fill(0n);G[t]=3n**BigInt(Math.max(r,0));G[0]=-(3n**BigInt(Math.max(-r,0)));
   const R=resultant(F,G);
   for(let h=1;h<=9;h++){const x=3n**BigInt(h),d=gcd(evaluate(F,x),evaluate(G,x));if(d>1n)nontrivialGcds++;
    if(R%d)throw Error('specialized gcd does not divide resultant');resultants++;}
  }
  for(const a of [6,9,15,24,40,65,100,160]){
   const A=BigInt(a),x=3n**A;if(x<2n*(1n+L))continue;
   const N=evaluate(F,x),goal=3n**(A*A);
   // Find the least integer d satisfying L^(2d+a) 16^a >= 3^(a^2).
   let lo=0n,hi=A*A;
   while(lo<hi){const mid=(lo+hi)/2n;if(L**(2n*mid+A)*16n**A>=goal)hi=mid;else lo=mid+1n;}
   let v=1n;for(let d=1n;d<lo;d++){v=v*3n%N;if(v===1n)throw Error('order too small');exponentsChecked++;}
   exactBoundTrials++;
  }
 }
 for(let b=1;b<=120;b++){
  const N=3n**BigInt(4*b)+1n;let v=1n;
  for(let d=1;d<=8*b;d++){v=v*3n%N;if((v===1n)!==(d===8*b))throw Error('exceptional order');}
  exceptionalOrders++;
 }
 for(let k=1;k<=35;k++){const n=BigInt(k)**4n+1n;let d=1,v=3n%n;
  while(v!==1n){v=v*3n%n;d++;}orders.push({k,order:d});}
 return {resultantSpecializations:resultants,nontrivialGcds,exactBoundTrials,strictlySmallerExponentsExcluded:exponentsChecked,
   exactPurePowerOrders:exceptionalOrders,directSmallOrders:orders,originalLeanVerdict:null};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
