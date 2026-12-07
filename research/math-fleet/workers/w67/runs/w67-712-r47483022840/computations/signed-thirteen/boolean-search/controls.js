function runControls(api, createMiniSat) {
  let seed = 712;
  const random = n => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed % n;
  };
  function profileFromArcs(id, arcs, holePredicate) {
    const n = arcs.length;
    const holes = [];
    const signedDegrees = Array(n).fill(0);
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) {
        for (let c = b + 1; c < n; c++) {
          const vertices = [a, b, c];
          const fork = vertices.some(v => vertices.filter(w => w !== v).every(w => arcs[v][w]));
          const hole = !fork && holePredicate(vertices);
          if (hole) holes.push(vertices.reduce((mask, v) => mask | (1 << v), 0));
          for (const v of vertices) signedDegrees[v] += fork ? 0 : hole ? -1 : 1;
        }
      }
    }
    return { id, vertices: n, holes, signedDegrees, pinnedArcs: arcs,
      maximumRow: n - 1, useSourceSetBound: true };
  }

  const records = [];
  for (let trial = 0; trial < 32; trial++) {
    const n = 3 + trial % 5;
    const arcs = Array.from({ length: n }, () => Array(n).fill(false));
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        const state = random(3);
        arcs[i][j] = state === 1;
        arcs[j][i] = state === 2;
      }
    }
    const profile = profileFromArcs("random-" + trial, arcs, () => true);
    const positive = api.runTemplate(profile, createMiniSat);
    if (!positive.satisfiable) throw Error("Pinned positive control failed");
    const changed = { ...profile, signedDegrees: profile.signedDegrees.slice() };
    changed.signedDegrees[trial % n]++;
    const negative = api.runTemplate(changed, createMiniSat);
    if (negative.satisfiable) throw Error("Changed-degree negative control failed");
    records.push({ trial, vertices: n, positive: positive.satisfiable,
      changedDegree: negative.satisfiable });
  }

  const parts = [0,0,0,0,0,1,1,1,1,2,2,2,2];
  const cyclicArcs = parts.map(a => parts.map(b => (a + 1) % 3 === b));
  const cyclic = profileFromArcs("cyclic-5-4-4", cyclicArcs,
    vertices => vertices.every(v => parts[v] === parts[vertices[0]]));
  cyclic.maximumRow = 7;
  const cyclicResult = api.runTemplate(cyclic, createMiniSat);
  if (!cyclicResult.satisfiable || cyclicResult.directVerification.ordinary !== 174 ||
      cyclicResult.directVerification.holes !== 18 || cyclicResult.directVerification.signed !== 156) {
    throw Error("Cyclic positive control failed");
  }
  return { randomPinnedControls: records, cyclic: cyclicResult,
    allControlsPassed: true, engine: "Meteor MiniSat asm.js", nativeLeanVerdict: null };
}
module.exports = { runControls };
