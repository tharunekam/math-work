function run() {
  let intervalFamilies = 0, disjointWitnesses = 0, weightedNets = 0, scaleCovers = 0;
  const sites = [-5,-3,0,1,5];
  const intervals = [];
  for (let j = 0; j < sites.length; ++j)
    for (let i = 0; i <= j; ++i)
      intervals.push({ lo: sites[i], hi: sites[j], mask: ((1 << (j-i+1))-1) << i });
  const check = (condition,message) => { if (!condition) throw Error(message); };
  function greedy(family) {
    const ends = [], witnesses = [];
    for (const a of family) { // intervals were generated in nondecreasing right-endpoint order
      if (ends.length && ends[ends.length-1] >= a.lo) continue;
      ends.push(a.hi); witnesses.push(a);
    }
    check(family.every(a => ends.some(x => a.lo <= x && x <= a.hi)), "missed interval");
    check(witnesses.every((a,i) => i === 0 || witnesses[i-1].hi < a.lo), "overlapping witnesses");
    return ends;
  }
  for (let F = 0; F < (1 << intervals.length); ++F) {
    const family = intervals.filter((_,i) => ((F >> i) & 1) !== 0);
    const T = greedy(family);
    ++intervalFamilies; disjointWitnesses += T.length;
    // Independently rule out any smaller hitting set of all possible endpoints.
    for (let bits = 0; bits < (1 << sites.length); ++bits) {
      const count = bits.toString(2).split("1").length-1;
      if (count < T.length) check(family.some(a => (a.mask & bits) === 0),"nonminimum transversal");
    }
  }
  for (let code = 1; code < 3**sites.length; ++code) {
    const w = sites.map((_,i) => Math.floor(code/3**i)%3);
    const m = w.reduce((a,b) => a+b);
    const mass = mask => w.reduce((sum,v,i) => sum + (((mask>>i)&1) ? v : 0),0);
    for (let d=1; d<=3; ++d) for (let g=1; g<=m; ++g) {
      const T = greedy(intervals.filter(a => d*mass(a.mask) >= g));
      check(g*T.length <= d*m,"mass bound");
      ++weightedNets;
      function visit(seq,first,union) {
        if (seq.length && mass(union) >= g) {
          check(T.some(x => seq.some(a => a.lo<=x && x<=a.hi)), "missed union at dense scale");
          ++scaleCovers;
        }
        if (seq.length === d) return;
        for (let i=first; i<intervals.length; ++i) visit([...seq,intervals[i]],i+1,union|intervals[i].mask);
      }
      visit([],0,0);
    }
  }
  return {intervalFamilies,disjointWitnesses,weightedNets,scaleCovers,sites};
}

console.log(JSON.stringify(run(), null, 2));
