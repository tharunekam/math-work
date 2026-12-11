function countBlocks(limit) {
  if (!Number.isSafeInteger(limit) || limit < 4 || limit > 100000000)
    throw Error("Choose an integral limit from 4 through 100000000");
  const composite = new Uint8Array(limit);
  for (let p = 3; p*p < limit; p += 2) if (!composite[p]) {
    for (let m = p*p; m < limit; m += 2*p) composite[m] = 1;
  }
  const primes = [];
  for (let p = 3; p < limit; p += 2) if (!composite[p]) primes.push(p);
  // The terminal prime is at least b+2 for cut b. A weight less than x therefore
  // already places both cuts in range(x); omitting 2 matches the registered total.
  const events = new Uint32Array(limit);
  let total = 0, longest = 0;
  for (let a=0; a<primes.length; a++) {
    let weight = 0;
    for (let b=a; b<primes.length; b++) {
      weight += primes[b];
      if (weight >= limit) break;
      if (b+1 >= weight) throw Error("Cut outside strict range");
      events[weight]++;
      total++;
      longest=Math.max(longest,b-a+1);
    }
  }
  const sample = {}, checkAt=new Set([10,100,1000,10000,100000,1000000,limit]);
  let seen = 0, failures = [], lastFail = 0, minAfter = null, minAt = null;
  for (let x=1; x<=limit; x++) {
    seen += events[x-1];
    if (2*seen<x) { lastFail=x; if(failures.length<1000) failures.push(x); }
    if (checkAt.has(x)) sample[x]=seen;
    if (x>=100 && (minAfter===null || 2*seen-x<minAfter)) {minAfter=2*seen-x;minAt=x;}
  }
  if (seen!==total) throw Error("Event count mismatch");
  return {limit, odd_primes:primes.length, short_blocks:total, longest, last_failing_cutoff:lastFail, failing_cutoffs:failures,
    smallest_doubled_cardinality_margin_from_100:minAfter, margin_first_attained_at:minAt, counts:sample};
}

function monotoneIntervals(limit) {
  // Independent implementation using a linear prime sieve and a sliding left cut.
  const lp=new Uint32Array(limit+1), primes=[];
  for(let n=2;n<=limit;n++) {
    if(lp[n]===0){lp[n]=n;primes.push(n);}
    for(const p of primes){if(p>lp[n] || n*p>limit)break;lp[n*p]=p;}
  }
  const sum=[0]; for(const p of primes) if(p!==2)sum.push(sum[sum.length-1]+p);
  function count(x) {
    let left=0,total=0;
    for(let right=1;right<sum.length && right<x;right++){
      if(sum[right]-sum[right-1]>=x)break;
      while(left<right && sum[right]-sum[left]>=x) left++;
      total+=right-left;
    }
    return total;
  }
  const small=[];
  for(let x=1;x<=23;x++)if(x>2*count(x))small.push(x);
  const intervals=[];
  for(let lo=24;lo<=limit;){
    const cardinality=count(lo),hi=Math.min(limit,2*cardinality);
    if(hi<lo)throw Error("Uncovered cutoff "+lo);
    intervals.push([lo,hi,cardinality]);lo=hi+1;
  }
  return {lower:24,upper:limit,interval_count:intervals.length,last_failure:small[small.length-1],failures_below_24:small,
      terminal_cardinality:count(limit),intervals};
}

const limit = Number(process.argv[2] ?? 10000000);
const histogram = countBlocks(limit);
const windows = monotoneIntervals(limit);
if (histogram.short_blocks !== windows.terminal_cardinality ||
    histogram.failing_cutoffs.join(",") !== windows.failures_below_24.join(","))
  throw Error("Independent counts disagree");
console.log(JSON.stringify({histogram,windows},null,2));
