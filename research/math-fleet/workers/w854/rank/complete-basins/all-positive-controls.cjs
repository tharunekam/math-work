function verifyFiniteThresholds(maximum) {
  let mapCount = 0;
  let attractingTerminals = 0;
  let unreachableLowStarts = 0;
  let comparisons = 0;
  let firstIntervals = 0;
  for (let size = 1; size <= maximum; size++) {
    const map = Array(size + 1).fill(0);
    function verify() {
      mapCount++;
      for (let t = 1; t <= size; t++) {
        if (map[t] !== t) continue;
        const cuts = [t];
        while (cuts.at(-1) > 1) {
          let a = 1;
          const last = cuts.at(-1);
          while (map[a] < last) a++;
          if (a === last) break;
          cuts.push(a);
        }
        const final = cuts.at(-1);
        if (final > 1) {
          unreachableLowStarts++;
          continue;
        }
        attractingTerminals++;
        firstIntervals += cuts.length - 1;
        for (let x = 1; x <= size; x++) {
          let point = x;
          let first = null;
          for (let n = 0; n <= 2 * size + 1; n++) {
            if (point === t && first === null) first = n;
            const criterion = x <= t && cuts[Math.min(n,cuts.length-1)] <= x;
            if (criterion !== (point === t)) throw Error(JSON.stringify({map,t,cuts,x,n,point}));
            point = map[point];
            comparisons++;
          }
          if (x < t) {
            const j = cuts.findIndex(a => a <= x);
            if (j !== first || !(cuts[j] <= x && x < cuts[j-1])) throw Error("first interval");
          } else if (first !== (x === t ? 0 : null)) throw Error("outside basin");
        }
      }
    }
    function enumerate(i) {
      if (i > size) return verify();
      for (let value = Math.max(i,map[i-1]); value <= size; value++) {
        map[i] = value;
        enumerate(i+1);
      }
    }
    enumerate(1);
  }
  return {maximum,monotone_extensive_maps:mapCount,complete_attracting_terminals:attractingTerminals,
          other_fixed_terminals:unreachableLowStarts,compared_exact_iterates:comparisons,
          disjoint_first_hit_intervals:firstIntervals,errors:[]};
}
console.log(JSON.stringify(verifyFiniteThresholds(10), null, 2));
