/* Exhaustive minimum-contact graph audit. No numerical geometry is used. */
function audit() {
  const rows = [];
  for (let n = 3; n <= 6; n++) {
    const pairs = [];
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) pairs.push([i, j]);
    const row = { n, dense: 0, threeCommonNeighbors: 0, fourClique: 0, fiveWheel: 0, unresolved: [] };
    for (let mask = 0; mask < 2 ** pairs.length; mask++) {
      let edgeCount = 0;
      for (let bits = mask; bits; bits &= bits - 1) edgeCount++;
      if (edgeCount <= 2 * n - 3) continue;
      row.dense++;
      const adjacency = Array(n).fill(0);
      pairs.forEach(([i, j], bit) => {
        if (mask >> bit & 1) { adjacency[i] |= 1 << j; adjacency[j] |= 1 << i; }
      });
      const commonThree = pairs.some(([i, j]) => {
        let count = 0;
        for (let bits = adjacency[i] & adjacency[j]; bits; bits &= bits - 1) count++;
        return count >= 3;
      });
      if (commonThree) { row.threeCommonNeighbors++; continue; }
      let clique = false;
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++)
        for (let k = j + 1; k < n; k++) for (let l = k + 1; l < n; l++)
          if ((adjacency[i] >> j & 1) && (adjacency[i] >> k & 1) &&
              (adjacency[i] >> l & 1) && (adjacency[j] >> k & 1) &&
              (adjacency[j] >> l & 1) && (adjacency[k] >> l & 1)) clique = true;
      if (clique) { row.fourClique++; continue; }
      let wheel = false;
      for (let center = 0; center < n; center++) {
        const neighbors = Array.from({ length: n }, (_, i) => i).filter(i => adjacency[center] >> i & 1);
        if (neighbors.length < 5) continue;
        const cycle = [neighbors[0]];
        function extend() {
          if (cycle.length === 5) { if (adjacency[cycle[4]] >> cycle[0] & 1) wheel = true; return; }
          for (const i of neighbors) if (!cycle.includes(i) && (adjacency[cycle.at(-1)] >> i & 1)) {
            cycle.push(i); extend(); cycle.pop();
          }
        }
        extend();
      }
      if (wheel) row.fiveWheel++;
      else row.unresolved.push({ mask, edgeCount, adjacency });
    }
    rows.push(row);
  }
  return rows;
}
const result = audit();
if (result.some(row => row.unresolved.length)) throw new Error("Unclassified dense graph");
const expected = [[0,0,0,0],[1,0,1,0],[56,56,0,0],[4944,4872,0,72]];
result.forEach((row, i) => {
  const actual = [row.dense, row.threeCommonNeighbors, row.fourClique, row.fiveWheel];
  if (JSON.stringify(actual) !== JSON.stringify(expected[i])) throw new Error("Count mismatch");
});
if (typeof module !== "undefined") module.exports = { audit, result };
if (typeof console !== "undefined") console.log(JSON.stringify(result, null, 2));
