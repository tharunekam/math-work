/** Replay a complete branch below an initially reserved two-native prefix. */
export function solveInitialNativePrefix(g, negative, initial, project, verify, pairCertificate) {
  const signature = p => p.map(([m,i]) => m+"-"+i).join("/");
  if (initial.length !== 2 || initial[0][0] !== 19) throw Error("wrong initial marked prefix");
  const conclusions = new Map();
  const entries = [];
  let physicalJoins = 0, classTransfers = 0, leafCount = 0, barePairLeaves = 0;
  function explore(prefix) {
    const k = signature(prefix);
    if (conclusions.has(k)) throw Error("duplicate recursive branch");
    let doc = pairCertificate(prefix);
    if (doc) barePairLeaves++;
    else {
      const result = project(g, prefix, negative);
      doc = result.contradiction ? result : result.proofs[0];
    }
    const checked = verify(g, negative, doc);
    if (signature(checked.prefix) !== k) throw Error("incorrect returned prefix");
    physicalJoins += checked.joins;
    classTransfers += checked.class_transfers;
    conclusions.set(k, doc);
    entries.push(doc);
    if (doc.contradiction || !doc.remaining.length) leafCount++;
    if (!doc.contradiction) for (const id of doc.remaining) explore([...prefix, [doc.required, id]]);
  }
  explore(initial);
  const visited = new Set();
  function checkCoverage(p) {
    const k = signature(p), d = conclusions.get(k);
    if (!d || visited.has(k)) throw Error("missing or repeated native child");
    visited.add(k);
    if (!d.contradiction) for (const i of d.remaining) checkCoverage([...p,[d.required,i]]);
  }
  checkCoverage(initial);
  if (visited.size !== entries.length) throw Error("unreachable proof node");
  return {fixed:[7,1352],initial,entries,receipt:{nodes:entries.length,leaf_count:leafCount,
    bare_pair_leaves:barePairLeaves,physical_joins:physicalJoins,class_transfers:classTransfers}};
}
