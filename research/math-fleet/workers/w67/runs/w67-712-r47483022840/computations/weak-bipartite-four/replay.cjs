// Replay a four-vertex graph-intersection copositivity certificate with integer arithmetic.
function verifyCertificate(proof) {
  if (proof.schema !== "four-vertex-cover-certificate-v1" || proof.constant !== 14)
    throw Error("Wrong certificate version or target.");
  const edges = [[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]];
  if (JSON.stringify(edges) !== JSON.stringify(proof.edgeOrder))
    throw Error("Wrong edge dictionary.");
  const graphCount = 64, labels = Array.from({length: graphCount}, (_, i) => i);
  function countBits(mask) {
    let count = 0;
    for (; mask; mask &= mask - 1) count++;
    return count;
  }
  const edgeCount = labels.map(countBits);
  const coverNumber = labels.map(graph => {
    let alpha = 0;
    for (let vertices = 0; vertices < 16; vertices++) {
      if (edges.every(([u,v], i) =>
        !(graph & (1 << i)) || !(vertices & (1 << u)) || !(vertices & (1 << v))))
        alpha = Math.max(alpha, countBits(vertices));
    }
    return 4 - alpha;
  });
  const matrix = labels.map(g => labels.map(h =>
    BigInt(14 * coverNumber[g & h] - edgeCount[g] * edgeCount[h])));
  // Mask zero has an all-zero row and column. Every other diagonal is positive.
  if (matrix[0].some(z => z !== 0n) || labels.slice(1).some(g => matrix[g][g] <= 0n))
    throw Error("Bad zero-mask reduction or diagonal.");
  const flag = g => 1n << BigInt(g - 1);
  const positiveSet = new Set([""]);
  let summands = 0, largest = 0n;
  for (const [key, written] of proof.positive) {
    const support = key.split(",").map(Number);
    if (positiveSet.has(key) || support.some((g,i) =>
      !Number.isInteger(g) || g < 1 || g > 63 || (i && g <= support[i-1])))
      throw Error("Malformed or repeated positive cone " + key);
    const witness = written.map(([g, multiplicity]) => [g,BigInt(multiplicity)]);
    if (!witness.length || witness.some(([g,w]) => !support.includes(g) || w <= 0n) ||
        new Set(witness.map(([g]) => g)).size !== witness.length)
      throw Error("Malformed nonnegative direction " + key);
    for (const g of support) {
      const dot = witness.reduce((s,[h,w]) => s + matrix[g][h] * w, 0n);
      if (dot < 0n) throw Error("Negative row-direction dot product at " + key);
    }
    for (const [g,w] of witness) {
      largest = largest > w ? largest : w;
      if (!positiveSet.has(support.filter(h => h !== g).join(",")))
        throw Error("Missing earlier face at " + key);
    }
    summands += witness.length;
    positiveSet.add(key);
  }
  const permutations = [];
  function extend(partial) {
    if (partial.length === 4) { permutations.push(partial); return; }
    for (let u = 0; u < 4; u++)
      if (!partial.includes(u)) extend([...partial, u]);
  }
  extend([]);
  const relabelings = permutations.map(p => labels.map(g => {
    let image = 0;
    edges.forEach(([u,v], i) => {
      if (!(g & (1 << i))) return;
      const a = p[u], b = p[v];
      const j = edges.findIndex(([x,y]) => (x===a && y===b) || (x===b && y===a));
      image |= 1 << j;
    });
    return image;
  }));
  const accepted = new Set();
  for (const image of relabelings) {
    for (const g of labels)
      for (const h of labels)
        if (matrix[g][h] !== matrix[image[g]][image[h]])
          throw Error("Relabeling fails to preserve matrix.");
    for (const support of proof.representatives) {
      if (!positiveSet.has(support.join(","))) throw Error("Ungrounded representative.");
      accepted.add(support.reduce((s,g) => s | flag(image[g]), 0n));
    }
  }
  const covers = proof.maximalSupports.map(raw => BigInt("0x" + raw));
  if (covers.some(s => !accepted.has(s))) throw Error("A listed support lacks a verified transport.");
  const adjacency = labels.map(g => g === 0 ? 0n : labels.slice(1).reduce((s,h) => {
    const entry = matrix[g][h];
    const allowed = g === h || entry <= 0n || entry * entry < matrix[g][g]*matrix[h][h];
    return allowed ? s | flag(h) : s;
  }, 0n));
  const covered = new Set();
  let leaves = 0;
  for (const [raw,rule] of proof.coverage) {
    const s = BigInt("0x" + raw);
    if (!Number.isSafeInteger(rule) || covered.has(s)) throw Error("Malformed coverage node.");
    if (rule < 0) {
      const idx = -1 - rule;
      if (idx >= covers.length || (s & covers[idx]) !== s)
        throw Error("The named positive cone does not cover this leaf.");
      leaves++;
    } else {
      const g = rule + 1;
      if (g > 63 || !(s & flag(g)) ||
          !covered.has(s & ~flag(g)) || !covered.has(s & adjacency[g]))
        throw Error("Missing alternative for a minimally supported minimizer.");
    }
    covered.add(s);
  }
  if (!covered.has((1n << 63n)-1n)) throw Error("Full support unresolved.");
  const extremizer = [[11,3n],[20,2n],[32,1n]];
  const equality = extremizer.reduce((s,[g,w]) => s+
    extremizer.reduce((q,[h,z]) => q +w*z*matrix[g][h],0n),0n);
  if (equality !== 0n) throw Error("Wrong attaining representative.");
  return {
    schema: "four-vertex-cover-replay-v1", exact_constant: 14, vertex_count: 4, graph_masks: 64,
    unordered_graph_pairs: 2080, positive_supports: positiveSet.size - 1,
    positive_direction_terms: summands, largest_term: largest.toString(), permutations: relabelings.length,
    supported_cones: covers.length, orbit_representatives: proof.representatives.length,
    coverage_nodes: covered.size, coverage_leaves: leaves, unresolved: 0,
    equality_masks_lex: extremizer.map(([g,w]) => [g,Number(w)]),
    arithmetic: "BigInt checks for every matrix, direction, curvature comparison and equality."
  };
}

module.exports = { verifyCertificate };
if (require.main === module) {
  const fs = require("node:fs"), zlib = require("node:zlib");
  const file = fs.readFileSync(process.argv[2]);
  const json = file[0] === 31 ? zlib.gunzipSync(file) : file;
  console.log(JSON.stringify(verifyCertificate(JSON.parse(json.toString("utf8"))), null, 2));
}
