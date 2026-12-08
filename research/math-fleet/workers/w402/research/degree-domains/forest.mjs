// The original positive-board interpreter supplies preorder IDs and literal
// paths. The observer records the end of each subtree and each backward reuse.
export function inspectForest(order, wire, bank, verifyDirect, classify) {
  const end = [], reuse = [], lastUse = [], flags = [];
  let closed = 0;
  function observe(id, rows, marks, paths) {
    flags[id] = classify(order, rows, marks, paths);
    if (flags[id]) closed++;
  }
  const original = verifyDirect(order, wire, bank, {
    pivot(id, pivot, rows, marks, paths) { observe(id, rows, marks, paths); },
    reuse(id, target, smallRows, smallMarks, rows, marks) {
      reuse[id] = target;
      lastUse[target] = id;
      observe(id, rows, marks, []);
    },
    closed(id, after) { end[id] = after; },
  });
  if (end.length !== original.nodes || flags.length !== original.nodes) throw Error('incomplete preorder');
  // An interior row may disappear only if no later instruction still needs it.
  // The root of a closed subtree remains available at its original logical ID.
  const interiorLast = Array(end.length).fill(-1);
  for (let i = end.length-1; i>=0; i--) {
    for (let child=i+1; child<end[i]; child=end[child]) {
      interiorLast[i] = Math.max(interiorLast[i], interiorLast[child], lastUse[child] ?? -1);
    }
  }
  const usable = new Uint8Array(end.length);
  const cuts = [];
  let retained = 0;
  for (let i=0; i<end.length;) {
    usable[i] = 1;
    retained++;
    if (flags[i] && end[i]>i+1 && interiorLast[i]<end[i]) {
      cuts.push([i, end[i]-i, flags[i]]);
      i=end[i];
    } else {
      i++;
    }
  }
  for (let i=0; i<end.length; i++) {
    if (usable[i] && reuse[i]!==undefined && !usable[reuse[i]]) throw Error('deleted a required cache target');
  }
  // Arbitrary named proof declarations could also share a subtree outside
  // the linear encounter schedule. This is an estimate for a different format.
  const seen = new Uint8Array(end.length), work = [0];
  let dag = 0;
  while (work.length) {
    const i = work.pop();
    if (seen[i]) continue;
    seen[i] = 1;
    dag++;
    if (reuse[i]!==undefined) { work.push(reuse[i]); continue; }
    if (flags[i]) continue;
    for (let child=i+1; child<end[i]; child=end[child]) work.push(child);
  }
  return {order, original: original.nodes, closed, retained, dag, cuts};
}
