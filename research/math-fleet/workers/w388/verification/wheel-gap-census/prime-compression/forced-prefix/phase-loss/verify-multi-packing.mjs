function audit(cases,heights) {
  const primes = [2,3,5,7,11,13,17,19];
  const rows = [];
  function cardinal(mask) {
    let count = 0;
    while (mask) { mask &= mask - 1; ++count; }
    return count;
  }
  for (const [u,x] of cases) {
    const old = primes.filter(p => p <= u), fresh = primes.filter(p => u < p && p <= x);
    const period = old.reduce((a,p) => a*p,1);
    let tests=0, feasible=0, intermediate=0, tripleNecessary=0, maxBenefit=0;
    let witness=null;
    for (let t=0;t<period;++t) for (const H of heights) {
      const sites = [];
      for (let n=1;n<=H;++n) if (old.every(p => (t+n)%p !== 0)) sites.push(n);
      if (sites.length>30) throw new Error("bit size");
      const full = 2**sites.length-1;
      const groups = fresh.map(p => {
        const masks = Array(p).fill(0);
        sites.forEach((n,i) => { masks[n%p] |= 2**i; });
        return masks.filter(Boolean);
      });
      // Direct exhaustive residue assignment, with no packing criterion.
      function direct(i,missing) {
        if (!missing) return true;
        if (i===groups.length) return false;
        return groups[i].some(mask => direct(i+1,missing & ~mask));
      }
      // Independent disjoint-edge optimization including every subedge.
      const edges = groups.map(a => {
        const e=[];
        for (const mask of a) for (let h=mask;h;h=(h-1)&mask) {
          const size=cardinal(h);
          if (size>1) e.push([h,size]);
        }
        return e;
      });
      function optimum(limit) {
        const memo = new Map();
        function recur(i,avail) {
          if (i===edges.length) return 0;
          const key=i*2**30+avail;
          if (memo.has(key)) return memo.get(key);
          let best=recur(i+1,avail);
          for (const [block,size] of edges[i]) if (size<=limit && (avail&block)===block)
            best=Math.max(best,size-1+recur(i+1,avail^block));
          memo.set(key,best);
          return best;
        }
        return recur(0,full);
      }
      const best=optimum(30), original=direct(0,full);
      const test=sites.length<=fresh.length+best;
      if (test!==original) throw new Error(JSON.stringify({u,x,t,H,sites,best}));
      ++tests;
      if (original) ++feasible;
      if (best) ++intermediate;
      if (best>maxBenefit) maxBenefit=best;
      if (original && sites.length>fresh.length+optimum(2)) {
        ++tripleNecessary;
        if (!witness) witness={t,H,sites,benefit:best};
      }
    }
    rows.push({u,x,period,tests,feasible,positiveBenefits:intermediate,tripleNecessary,maxBenefit,witness});
  }
  return {method:"independent complete residue assignment and all disjoint multirow subedges",heights,rows};
}
function report() {
  return {
    small:audit([[2,3],[2,5],[2,7],[3,5],[3,7],[3,11],[5,7],[5,11],[5,13],[7,11],[7,13],[7,17]], [0,1,2,5,7,11,15,18,19,22,25,29,31,37,41,47,53]),
    extended:audit([[2,19],[3,19]], [23,25,27,29,31,32,33,34])
  };
}
console.log(JSON.stringify(report(),null,2));
