function cutoffCensus(X) {
  const H = Math.ceil(X ** 0.525);
  const scales = [0.5, 1, Math.SQRT2, 2];
  const cutoffs = scales.map(a => Math.floor(Math.exp(a * Math.sqrt(Math.log(X)))));
  const maxShift = Math.max(...cutoffs);
  const low = X + 1 - maxShift, high = X + H;
  const root = Math.floor(Math.sqrt(high));
  const smallComposite = new Uint8Array(root + 1);
  const composite = new Uint8Array(high - low + 1);
  for (let p = 2; p <= root; p++) {
    if (smallComposite[p]) continue;
    if (p*p <= root) for (let k = p*p; k <= root; k += p) smallComposite[k] = 1;
    let k = Math.max(p*p, Math.ceil(low / p) * p);
    for (; k <= high; k += p) composite[k-low] = 1;
  }
  const primes = [];
  for (let i=0; i<composite.length; i++) if (!composite[i]) primes.push(low+i);
  const fib = [0,1];
  while (fib[fib.length-1] <= maxShift) fib.push(fib[fib.length-1]+fib[fib.length-2]);
  const shifts = new Set();
  for (let s=2; s<fib.length; s++) for (let t=2; t<fib.length; t++) {
    const u = fib[s]+fib[t]**2;
    if (u<=maxShift && (fib[s]%2 || fib[t]%2)) shifts.add(u);
  }
  const ordered = [...shifts].sort((a,b)=>a-b);
  const count = new Uint16Array(H);
  const byParity = [0,1].map(parity=>({parity,eligible_shifts:0,inputs:Math.floor((high+parity)/2)-Math.floor((X+parity)/2),occupied:0,at_least_two:0,incidences:0,ordered_distinct_pairs:0,max_multiplicity:0}));
  const results=[];
  let j=0;
  for (let z=0; z<cutoffs.length; z++) {
    while (j<ordered.length && ordered[j]<=cutoffs[z]) {
      const u=ordered[j++];
      const totals=byParity[1-u%2]; totals.eligible_shifts++;
      for (const p of primes) {
        const n=p+u;
        if(n<=X)continue;
        if(n>high)break;
        const i=n-X-1, old=count[i]++;
        if(!old)totals.occupied++;
        if(old===1)totals.at_least_two++;
        totals.incidences++;
        totals.ordered_distinct_pairs+=2*old;
        totals.max_multiplicity=Math.max(totals.max_multiplicity,old+1);
      }
    }
    results.push({scale:scales[z],cutoff:cutoffs[z],parities:byParity.map(t=>({...t}))});
  }
  let rejected=0; const controls=[];
  for(let i=0;i<H;i++) if(!count[i]){rejected++;if(controls.length<50)controls.push(X+1+i);}
  if(rejected!==H-byParity[0].occupied-byParity[1].occupied)throw Error("join");
  for(const r of results)for(const t of r.parities) {
    if(t.occupied>t.inputs || t.ordered_distinct_pairs<2*(t.incidences-t.occupied) || t.ordered_distinct_pairs<2*t.at_least_two)throw Error("moment");
  }
  return {X,H,prime_sieve_low:low,prime_sieve_high:high,number_of_primes_in_sieve:primes.length,results,unrepresented_below_largest_cutoff:rejected,first_fifty_controls:controls};
}

if (typeof module !== "undefined") {
  module.exports = cutoffCensus;
  if (require.main === module) console.log(JSON.stringify(cutoffCensus(Number(process.argv[2]))));
}
