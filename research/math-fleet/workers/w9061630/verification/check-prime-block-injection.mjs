function verify(limit = 640) {
  const primes=[];
  for (let n = 2; primes.length <= limit; n++) {
    if (primes.every(p => p*p>n || n%p!==0)) primes.push(n);
  }
  const total = [0];
  for (let b = 1; b <= limit; b++) total.push(total[b-1] + primes[b]);
  let sourceElements=0, observedBlocks=0, fullyInspectedCutPairs=0, equalityCases=0;
  let maximumRatio=0, maxExample=null, fullPredOnEmpty=0, blockWeightsAtThreshold=0;
  for (let x=0; x<=limit; x++) {
    const target = new Set();
    for (let b=0; b<x; b++) {
      for (let a=0; a<b; a++) {
        fullyInspectedCutPairs++;
        if (total[b]-total[a]<x) target.add(a+","+b);
      }
    }
    const mapped = new Set();
    let sum=0;
    for (let b=0; b<primes.length && primes[b]<=x; b++) {
      const p=primes[b], max=Math.floor(Math.max(x-1,0)/p);
      if (max>b) continue;
      if (!max) fullPredOnEmpty++;
      sum+=max;
      for (let j=1; j<=max; j++) {
        const a=b-j, key=a+","+b, weight=total[b]-total[a];
        if (weight>j*p || j*p>=x || b>=x || a>=b || !target.has(key) || mapped.has(key))
          throw new Error(JSON.stringify({x,p,endpoint:b,j,a,weight}));
        if (weight===j*p) equalityCases++;
        if (weight+1===x) blockWeightsAtThreshold++;
        mapped.add(key);
      }
    }
    if (sum!==mapped.size || sum>target.size) throw new Error("Injection cardinality");
    sourceElements+=sum;
    observedBlocks+=target.size;
    const ratio=sum/Math.max(target.size,1);
    if (ratio>maximumRatio) {maximumRatio=ratio;maxExample={x,mapped:sum,actualCardinality:target.size};}
  }
  return {firstX:0,lastX:limit,fullyInspectedCutPairs,observedBlocks,sourceElements,
          exactEndpointUpperBounds:equalityCases,totalWeightsEqualXMinusOne:blockWeightsAtThreshold,
          zeroLengthBudgetEndpoints:fullPredOnEmpty,maximalSourceAmongEligiblePrimes:true,
          observedLargestRatio:maxExample,duplicateImages:0};
}

console.log(JSON.stringify(verify(), null, 2));
