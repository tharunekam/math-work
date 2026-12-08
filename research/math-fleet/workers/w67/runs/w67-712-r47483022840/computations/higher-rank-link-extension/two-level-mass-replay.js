function replay(){
  const choose=(n,k)=>{let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x};
  const fact=n=>{let x=1n;for(let i=2;i<=n;i++)x*=BigInt(i);return x};
  function* subsets(n,k,at=0,p=[]){if(k===0){yield p;return}for(let i=at;i<=n-k;i++)yield*subsets(n,k-1,i+1,[...p,i])}
  function* partitions(n,cap=n,p=[]){if(n===0){yield p;return}for(let i=Math.min(cap,n);i>=1;i--)yield*partitions(n-i,i,[...p,i])}
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const reduce=(a,b)=>{let g=gcd(a,b);return [a/g,b/g]};
  const greater=(a,b)=>a[0]*b[1]>b[0]*a[1];
  function dp(n,r,a,lo,hi){let c=Array(r+1).fill(0n);c[0]=1n;for(let i=0;i<n;i++){let exp=BigInt(a[i]||0),l=lo**exp,h=hi**exp;for(let j=Math.min(i+1,r);j>=0;j--)c[j]=c[j]*h+(j?c[j-1]*l:0n)}return c[r]}
  let cases=0,explicit=0,zeroDerivatives=0;
  for(let n=4;n<=10;n++)for(let r=3;r<n;r++)for(let a of partitions(r))for(let q of [n+1,3*n]){
    let lo=BigInt(q-(n-r)),hi=BigInt(q+r),sum=0n,derivative=0n;
    for(let B of subsets(n,r)){let p=1n,d=0n;for(let i=0;i<a.length;i++){let low=B.includes(i);p*=(low?lo:hi)**BigInt(a[i]);d+=BigInt(a[i]*(low?-(n-r):r))}sum+=p;derivative+=d;explicit++}
    if(sum!==dp(n,r,a,lo,hi)||derivative!==0n)throw Error("identity failed");
    cases++;zeroDerivatives++;
  }
  // Coefficients from the durable row-specific construction, multiplied by 27.
  let terms=[[[1,1,1,1,1,1],151200n*27n],[[2,1,1,1,1],306000n*27n],[[3,1,1,1],75600n*27n],[[4,1,1],9600n*27n],[[2,2,1,1],6560n*27n],[[2,2,2],80n*27n],[[3,2,1],5980n*3n],[[3,3],80n]];
  let best=[0n,1n],bestq=0;const n=10,r=6,M=choose(n,r);
  for(let q=300;q<=390;q++){let lo=BigInt(q-2),hi=BigInt(q+3),Q=BigInt(q);
    let num=terms.reduce((s,[a,c])=>s+c*dp(n,r,a,lo,hi),0n)-27n*M*fact(r)*lo**6n;
    let den=27n*M*((10n*Q)**6n-6n*lo**6n-4n*hi**6n);
    let f=reduce(num,den);if(greater(f,best)){best=f;bestq=q}
  }
  // independent explicit enumeration of the selected assignment average.
  let q=BigInt(bestq),lo=q-2n,hi=q+3n,sum=0n;
  for(let B of subsets(n,r))for(let [a,c] of terms){let p=1n;for(let i=0;i<a.length;i++)p*=(B.includes(i)?lo:hi)**BigInt(a[i]);sum+=c*p}
  let direct=reduce(sum-27n*M*fact(r)*lo**6n,27n*M*((10n*q)**6n-6n*lo**6n-4n*hi**6n));
  const prior=[100944670656035866723n,183871557109834045533n];
  if(!greater(best,prior)||direct[0]!==best[0]||direct[1]!==best[1])throw Error("rank six check");
  let gain=reduce(best[0]*prior[1]-prior[0]*best[1],best[1]*prior[1]);
  return {status:"passed",parameter_cases:cases,explicit_subset_evaluations:explicit,zero_first_derivative_checks:zeroDerivatives,rank_six_q_values:91,rank_six_independent_assignments:Number(M),rank_six_direct_monomials:Number(M)*terms.length,best_q:bestq,bound:best.map(String),gain:gain.map(String)};
}
console.log(JSON.stringify(replay(), null, 2));
