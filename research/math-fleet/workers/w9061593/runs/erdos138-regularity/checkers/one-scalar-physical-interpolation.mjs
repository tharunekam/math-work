// Certified finite check of one scalar test for all local original interpolation choices.
// The two digit indicators on {0,1,3,4} are genuine order-two Freiman maps.
function replay(prime, side, stepLimit) {
  const mod = x => (x % prime + prime) % prime;
  const inverse = Array(prime).fill(0);
  for (let x = 1; x < prime; ++x) {
    for (let y = 1; y < prime; ++y) if (mod(x*y) === 1) inverse[x] = y;
  }
  const digits = [0, 1, 3, 4];
  const sites = digits.flatMap(x => digits.map(y => ({
    x, y, phi: [1, x, y, mod(x*y)], output: [+(x >= 3), +(y >= 3)]
  })));
  const falseAt = sites.map(() => new Set());
  let boxes = 0, spanTests = 0, trueTests = 0;

  function reducedSystem(anchors) {
    const k = anchors.length;
    const rows = Array.from({length: 4}, (_, i) => [
      ...anchors.map(j => sites[j].phi[i]),
      ...Array.from({length: 4}, (_, j) => +(i === j))
    ]);
    for (let j = 0; j < k; ++j) {
      let pivot = j;
      while (pivot < 4 && !rows[pivot][j]) ++pivot;
      if (pivot === 4) return null;
      [rows[pivot], rows[j]] = [rows[j], rows[pivot]];
      const scale = inverse[rows[j][j]];
      rows[j] = rows[j].map(x => mod(x * scale));
      for (let i = 0; i < 4; ++i) {
        if (i === j) continue;
        const multiplier = rows[i][j];
        rows[i] = rows[i].map((v, c) => mod(v - multiplier * rows[j][c]));
      }
    }
    return rows.map(row => row.slice(k));
  }
  function inspectBox(members) {
    function inspectAnchors(anchors, start) {
      const system = reducedSystem(anchors);
      if (!system) return;
      for (const ix of members) {
        if (!anchors.length) continue;
        const x = sites[ix];
        const solution = system.map(row => mod(row.reduce((sum,c,i) => sum + c*x.phi[i], 0)));
        if (solution.slice(anchors.length).some(Boolean)) continue;
        ++spanTests;
        const discrepancy = x.output.map((coord,j) => mod(coord -
          anchors.reduce((sum, ix, i) => sum + solution[i]*sites[ix].output[j], 0)));
        if (discrepancy.every(v => v === 0)) {
          ++trueTests;
        } else {
          const first = discrepancy.find(v => v !== 0);
          falseAt[ix].add(discrepancy.map(v => mod(v*inverse[first])).join(','));
        }
      }
      if (anchors.length === 4) return;
      for (let i = start; i < members.length; ++i) inspectAnchors([...anchors, members[i]], i+1);
    }
    inspectAnchors([], 0);
  }
  for (let step = 1; step <= stepLimit; ++step) {
    // Every nonempty original box must start before at least one actual site.
    const maxStart = Math.min(4, prime - 1 - step*(side - 1));
    for (let a = 0; a <= maxStart; ++a) for (let b = 0; b <= maxStart; ++b) {
      const inside = (x, start) => x >= start && (x-start) % step === 0 && (x-start)/step < side;
      const members = sites.map((_,i) => i).filter(i => inside(sites[i].x,a) && inside(sites[i].y,b));
      if (!members.length) continue;
      ++boxes;
      inspectBox(members);
    }
  }
  let missedSum = 0, minMiss = sites.length + 1, best = null;
  for (let a = 0; a < prime; ++a) for (let b = 0; b < prime; ++b) {
    // The annihilator of a nonzero scalar probe is a single projective direction.
    const direction = b !== 0 ? '1,' + mod(-a*inverse[b]) : '0,1';
    const missed = falseAt.filter(set => a === 0 && b === 0 ? set.size > 0 : set.has(direction)).length;
    missedSum += missed;
    if (missed < minMiss) { minMiss = missed; best = [a,b]; }
  }
  const candidates = falseAt.reduce((sum, s) => sum + s.size, 0);
  if (missedSum > prime*candidates) throw Error('Single-probe average exceeded the integer union bound');
  return {prime, side, step_limit:stepLimit, genuine_sites:sites.length, occupied_boxes:boxes,
    independent_span_tests:spanTests, true_interpolations:trueTests,
    projective_false_directions_per_site:falseAt.map(s=>s.size), all_probes_missed_site_total:missedSum,
    union_upper_total:prime*candidates, best_probe:best, best_missed_sites:minMiss};
}
const cases = [[17,3,2],[17,5,1],[31,5,2],[61,5,2],[251,5,2]];
console.log(JSON.stringify(cases.map(c => replay(...c)), null, 2));
