export function replayOrderContradiction(model, proof) {
  const adjacency = Array.from({ length: model.count }, () => []);
  for (const [from, to, strict] of model.edges) adjacency[from].push([to, strict]);
  const gaps = new Map(model.gaps.map(gap => [gap.index, gap]));
  function strictPath(from, to) {
    const n = model.count;
    const parents = new Int32Array(2 * n).fill(-1);
    const queue = [from];
    parents[from] = from;
    for (let head = 0; head < queue.length; head++) {
      const state = queue[head];
      if (state === to + n) {
        let here = state;
        let length = 0;
        while (parents[here] !== here) { length++; here = parents[here]; }
        return length;
      }
      for (const [next, positive] of adjacency[state % n]) {
        const entry = next + (positive || state >= n ? n : 0);
        if (parents[entry] >= 0) continue;
        parents[entry] = state;
        queue.push(entry);
      }
    }
    return 0;
  }
  let edgesUsed = 0;
  for (const [index, axis] of proof.initialForces) {
    const gap = gaps.get(index);
    if (!gap || (axis !== 0 && axis !== 1)) throw new Error("bad collapse choice");
    const length = strictPath(...gap.ends[1 - axis]);
    if (!length) throw new Error("opposite dimension need not be positive");
    edgesUsed += length;
    const [low, high] = gap.ends[axis];
    adjacency[high].push([low, 0]);
  }
  const gap = gaps.get(proof.rootConflict);
  if (!gap) throw new Error("missing final conflict");
  const widths = gap.ends.map(ends => strictPath(...ends));
  if (widths.some(length => !length)) throw new Error("no positive-area conflict");
  return { forced: proof.initialForces.length, positivePathEdges: edgesUsed + widths[0] + widths[1] };
}
