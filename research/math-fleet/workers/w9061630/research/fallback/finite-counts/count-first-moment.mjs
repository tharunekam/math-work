function finiteBlockCounts(limit) {
  if (!Number.isSafeInteger(limit) || limit < 3 || limit > 100000000) throw new Error("Unsupported finite limit");
  // One bit per odd integer; one byte per attained sum with checked overflow.
  const composite = new Uint8Array(Math.ceil(limit/16));
  const isComposite = p => (composite[p>>>4] >>> ((p>>>1)&7)) & 1;
  for(let a=3;a*a<limit;a+=2){
    if(isComposite(a))continue;
    for(let m=a*a;m<limit;m+=2*a)composite[m>>>4] |= 1<<((m>>>1)&7);
  }
  let count=0;
  for(let p=3;p<limit;p+=2)if(!isComposite(p))count++;
  const primes=new Uint32Array(count);
  for(let p=3,j=0;p<limit;p+=2)if(!isComposite(p))primes[j++]=p;
  const bySum=new Uint8Array(limit);
  let visits=0, peakMultiplicity=0;
  for(let a=0;a<primes.length;a++) {
    let weight=0;
    for(let b=a;b<primes.length;b++) {
      weight += primes[b];
      if(weight>=limit) break;
      const v=bySum[weight]+1;
      if(v>255)throw new Error("Counter overflow");
      bySum[weight]=v;
      peakMultiplicity=Math.max(peakMultiplicity,v);
      visits++;
    }
  }
  // The condition b<x in the registered cuts is automatic: every block's final
  // prime is at least b+2 and a nonempty block has sum at least that prime.
  let blocks=0,failing=0,lastFailure=null,minSlack=null,minSlackAt=null;
  const runs=[],snapshots=[], boundaries=new Set([3,5,10,20,50,100,200,500,1000,10000,100000,1000000,10000000,limit]);
  for(let x=0;x<=limit;x++) {
    if(x) blocks+=bySum[x-1];
    const slack=2*blocks-x;
    if(minSlack===null||slack<minSlack){minSlack=slack;minSlackAt=x;}
    if(slack<0) {
      failing++;
      lastFailure=x;
      if(runs.length && runs[runs.length-1][1]===x-1) runs[runs.length-1][1]=x;
      else runs.push([x,x]);
    }
    if(boundaries.has(x)) snapshots.push({x,blocks,twiceCardMinusX:slack});
  }
  if(blocks!==visits)throw new Error("Summation mismatch");
  return {limit,oddPrimes:primes.length,nonemptyBlocksScanned:visits,maximumMultiplicity:peakMultiplicity,
          failingXCount:failing,lastFailure,minTwiceCardMinusX:minSlack,attainedFirstAt:minSlackAt,
          failingRuns:runs,snapshots};
}

function slidingWindowAudit(result) {
  const small = Array.from({length:641}, (_,i)=>i);
  const xs = [...new Set([...small,...result.snapshots.map(s=>s.x)])].sort((a,b)=>b-a);
  const windows=xs.map(x=>({x,queue:[],start:0,weight:0,count:0}));
  const bound=result.limit;
  const base=[];
  for(let candidate=3;candidate*candidate<bound;candidate+=2){
    let prime=true;
    for(const p of base){
      if(p*p>candidate)break;
      if(candidate%p===0){prime=false;break;}
    }
    if(prime)base.push(candidate);
  }
  let primesSeen=0;
  const segment=65536;
  for(let first=3;first<bound;first+=2*segment){
    const end=Math.min(bound,first+2*segment);
    const flags=new Uint8Array(Math.ceil((end-first)/2));
    for(const p of base){
      if(p*p>=end)break;
      let at=Math.max(p*p,Math.ceil(first/p)*p);
      if(at%2===0)at+=p;
      for(let j=at;j<end;j+=2*p) flags[(j-first)/2]=1;
    }
    for(let j=0;j<flags.length;j++){
      if(flags[j])continue;
      const p=first+2*j;
      primesSeen++;
      for(const w of windows){
        if(p>=w.x)break;
        w.queue.push(p);
        w.weight+=p;
        while(w.weight>=w.x)w.weight-=w.queue[w.start++];
        w.count+=w.queue.length-w.start;
        if(w.start>=2048 && 2*w.start>w.queue.length) {
          w.queue=w.queue.slice(w.start);
          w.start=0;
        }
      }
    }
  }
  const totals=new Map(windows.map(w=>[w.x,w.count]));
  if(primesSeen!==result.oddPrimes)throw Error("Prime census mismatch");
  for(const sample of result.snapshots){
    if(totals.get(sample.x)!==sample.blocks)throw Error("Independent total at "+sample.x);
  }
  const sumSmall=small.reduce((a,x)=>a+totals.get(x),0);
  if(sumSmall!==133526)throw Error("Literal two-cut baseline through 640 disagrees");
  const firstFailures=small.filter(x=>2*totals.get(x)<x);
  const expected=[...Array.from({length:13},(_,i)=>i+1),15,17,23];
  if(firstFailures.join(",")!==expected.join(","))throw Error("Small exceptional points disagree");
  return {segmentedOddPrimeCount:primesSeen,cutoffsChecked:xs.length,allSmallCutoffs:[0,640],
          smallAggregate:sumSmall,largeCheckpoints:result.snapshots.filter(s=>s.x>640).length,
          windowCountsAgree:true};
}

const result=finiteBlockCounts(100000000);
console.log(JSON.stringify({registeredBlockCounts:result,independent:slidingWindowAudit(result)},null,2));
