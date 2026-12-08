// Exhaustive finite verification of simultaneous row deletion.
// Run with node verify-sharp-physical-row-cores.mjs.
function replay(lengths, thresholds) {
  const volume = lengths.reduce((product, width) => product * width, 1);
  const full = (1 << volume) - 1;
  const holeThresholds = lengths.map((width, i) => width - thresholds[i] + 1);
  const basisSize = holeThresholds.reduce((product, threshold) => product * threshold, 1);
  const count = new Uint8Array(full + 1);
  for (let mask = 1; mask <= full; ++mask) count[mask] = count[mask >> 1] + (mask & 1);
  const rows = [];
  let stride = 1;
  for (let axis = 0; axis < lengths.length; ++axis) {
    const width = lengths[axis];
    for (let site = 0; site < volume; ++site) {
      if (Math.floor(site / stride) % width !== 0) continue;
      let row = 0;
      for (let t = 0; t < width; ++t) row |= 1 << (site + t * stride);
      rows.push([row, holeThresholds[axis]]);
    }
    stride *= width;
  }
  let emptyCores = 0, minimum = volume, changed = 0;
  let largest = { lost: 0, holes: 1 };
  for (let holes = 0; holes <= full; ++holes) {
    let removed = holes;
    for (;;) {
      const before = removed;
      for (const [row, threshold] of rows) {
        if (count[removed & row] >= threshold) removed |= row;
      }
      if (before === removed) break;
    }
    const lost = count[removed], initial = count[holes];
    if (lost * basisSize > initial * volume) throw Error('Tensor-span bound contradicted');
    if (lost > initial) ++changed;
    if (lost === volume) {
      ++emptyCores;
      minimum = Math.min(minimum, initial);
    }
    if (initial && lost * largest.holes > initial * largest.lost) largest = {lost, holes: initial};
  }
  if (minimum !== basisSize) throw Error('Sharp threshold contradicted');
  return {dims: lengths, minimum_row_size: thresholds, initial_subsets: full + 1,
          empty_cores: emptyCores, changed_domains: changed, minimum_holes_for_empty_core: minimum,
          sharp_amplification: largest};
}
const cases = [[[4,4],[2,3]],[[4,4],[3,3]],[[3,5],[2,4]],[[2,2,3],[2,2,2]],[[3,3,2],[2,3,2]],[[2,2,2,2],[2,2,1,2]]];
const output = cases.map(([lengths, thresholds]) => replay(lengths, thresholds));
console.log(JSON.stringify(output, null, 2));
