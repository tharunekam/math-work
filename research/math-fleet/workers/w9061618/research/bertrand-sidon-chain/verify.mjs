function regression() {
  const isPrime = n => {
    if (n < 2) return false;
    for (let k=2; k*k<=n; ++k) if (n%k===0) return false;
    return true;
  };
  const checkSidon = points => {
    const sums = new Set();
    for (let i=0; i<points.length; ++i) {
      for (let j=0; j<=i; ++j) {
        const x=points[i]+points[j];
        if (sums.has(x)) return false;
        sums.add(x);
      }
    }
    return true;
  };
  const poles = n => {
    const primes=[];
    for (let k=n+1;k<=2*n;++k) if (isPrime(k)) primes.push(k);
    if (!primes.length) throw Error('empty Bertrand interval');
    return [...new Set([primes[0],primes[primes.length-1]])];
  };
  const block=p => Array.from({length:p},(_,i)=>2*p*p+2*p*i+(i*i)%p);
  let seeds=0,extensions=0,pairs=0,cutoffs=0,plateaus=0,endpointChecks=0,gapChecks=0;
  for (let mask=0;mask<64;++mask) {
    const seed=Array.from({length:6},(_,i)=>i+1).filter(x=>mask&(1<<(x-1)));
    if (!checkSidon(seed)) continue;
    ++seeds;
    for (const p of poles(6)) {
      const e=4*p*p,partial=seed.concat(block(p));
      if (partial.length<p || e>4*partial.length**2) throw Error('first endpoint');
      for (const q of poles(e)) {
        const end=4*q*q,all=partial.concat(block(q));
        if (all.some((x,i)=>i>0&&x<=all[i-1])) throw Error('order');
        if (!checkSidon(all)) throw Error('colliding unordered sums');
        if (end>4*all.length**2) throw Error('second endpoint');
        if (all.filter(x=>x<=6).join()!==seed.join()) throw Error('seed');
        for (let i=0;i<all.length;++i) {
          const from=Math.max(e,all[i]), to=i+1<all.length?all[i+1]-1:end;
          if (from>to) continue;
          if (to>256*(i+1)**4) throw Error('intervening bound');
          cutoffs+=to-from+1;
          ++plateaus;
        }
        const gap=e*e, before=all.filter(x=>x<=gap);
        if (before.length!==partial.length || before.length**4>gap) throw Error("matching upper bound at the squared cap");
        ++gapChecks;
        ++extensions;
        endpointChecks+=2;
        pairs+=all.length*(all.length+1)/2;
      }
    }
  }
  return {seed_bound:6,subsets:64,sidon_seeds:seeds,two_block_extensions:extensions,unordered_sums_including_diagonals:pairs,cofinal_endpoint_checks:endpointChecks,matching_fourth_power_gap_checks:gapChecks,integer_cutoffs_checked_by_monotonicity:cutoffs,constant_count_plateaus:plateaus,prime_choices:'Both extreme primes in each Bertrand interval.',result:'pass'};
}
console.log(JSON.stringify(regression(),null,2));
