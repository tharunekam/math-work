'use strict';
function valuation(n){let s=0;while(n%2===0){n/=2;s++;}return s;}
function replay(){
  let odd=1n,tests=0,forced=0;
  const byVal={};
  for(let g=2;g<=2048;g++){
    const prev=g-1;
    odd=odd*BigInt(prev/2**valuation(prev))%1048576n;
    if(g%2)continue;
    const s=valuation(g),mod=1n<<BigInt(s+1);
    for(let A=4;A<=29;A++){
      const K=2**A;
      if(g>=K || g*(A-1)>=2*K || K<=2**(s+1)*g)continue;
      let actual=1n;
      for(let i=1;i<g;i++){const t=K+i;actual=actual*BigInt(t/2**valuation(t))%mod;}
      if(actual!==odd%mod)throw Error('stabilization');
      tests++;if(actual!==1n)forced++;byVal[s]=(byVal[s]||0)+1;
    }
  }
  return {maximumTestedGap:2048,largestTestedExponent:29,stableComparisons:tests,failedNecessaryResidues:forced,byVal};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay()));
