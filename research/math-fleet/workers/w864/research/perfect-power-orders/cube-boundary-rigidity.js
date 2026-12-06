'use strict';
function icbrt(n){let lo=0n,hi=1n;while(hi**3n<=n)hi*=2n;while(hi-lo>1n){const m=(lo+hi)/2n;if(m**3n<=n)lo=m;else hi=m;}return lo;}
function divisors(n){const ds=[];for(let j=2n;j*j<=n;j++)if(n%j===0n){ds.push(j);if(j*j<n)ds.push(n/j);}return ds;}
function verify(){
 let pairs=0,large=0,identities=0,boundary=0,largestExceptions=[];
 for(let b=1n;b<=34n;b++){
  const maxL=130n;
  for(let L=2n;L<=maxL;L++){
   // Every possible ordered pair arises by taking the smaller A and the sum jL.
   // j≤b, A<2b/j; the integer identity now enumerates factors independently.
   for(let j=1n;j<=b;j++)for(let A=1n;A*j<2n*b;A++){
    const B=j*L-A;if(B<A||B<1n)continue;
    if(A*B!==b*L-j)continue;
    const U=b*L**3n,N=U+1n,d=L*A+1n;
    if(d*(L*B+1n)!==N||(A*j-b)*L!==A*A-j)throw Error('factor identity');
    pairs++;
    if((b+1n)**2n<=L){large++;const c=icbrt(b);if(c**3n!==b||A!==c||j!==c*c||L*B+1n!==(c*L)**2n-c*L+1n)throw Error('large classification');}
    if(A*A===j){identities++;if(A**3n!==b)throw Error('cube');}
    else if(L*b>0n&&largestExceptions.length<8&&L>2n*b)largestExceptions.push([String(b),String(L),String(A),String(j)]);
   }
  }
 }
 // Independent direct divisor search, including every congruent divisor on both sides.
 for(let b=1n;b<=15n;b++)for(let L=2n;L<=35n;L++){
  const N=b*L**3n+1n, ds=divisors(N).filter(d=>(d-1n)%L===0n);
  for(const d of ds){
   const A=(d-1n)/L,B=(N/d-1n)/L;if((A+B)%L!==0n)throw Error('sum');
   const j=(A+B)/L;
   if((A*j-b)*L!==A*A-j)throw Error('reverse identity');
   if(L>=(b+1n)**2n){const c=icbrt(b);if(c**3n!==b||!(d===1n+c*L||d===1n-c*L+(c*L)**2n))throw Error('direct large');}
   boundary++;
  }
 }
 let sharp=0;for(let b=2n;b<=1000n;b++){const L=b*b+2n*b,A=b+1n,B=L-A;if((1n+L*A)*(1n+L*B)!==1n+b*L**3n||A*A===1n)throw Error('sharpness');sharp++;}
 return {sharpBoundaryExamples:sharp,boundedPairs:pairs,largeClassifiedPairs:large,exactCubePairs:identities,directDivisorChecks:boundary,examplesBeyondTwiceB:largestExceptions};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
