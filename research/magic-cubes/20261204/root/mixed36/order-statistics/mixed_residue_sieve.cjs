"use strict";

function enumerateCubeResidues() {
  const H = 100000;
  const T = 81000;
  const cube = n => n * n * n;
  const mod = 9 * 7 * 13 * 19;
  const minSum = cube(H + 1);
  const maxSum = cube(T) + cube(T - 1);
  const cubeResidues = new Uint8Array(mod);
  for (let n = 0; n < mod; n++) cubeResidues[cube(n) % mod] = 1;
  const exactRoots = new Map();
  for (let a = 1; cube(a) <= maxSum - minSum; a++) exactRoots.set(cube(a), a);

  // Each representative lists every eligible high root with a matching cube residue.
  const highRoots = new Map();
  function candidates(residue) {
    if (highRoots.has(residue)) return highRoots.get(residue);
    const list = [];
    for (let d = H + 1; cube(d) < maxSum; d++) {
      const remainder = (residue + mod - (cube(d) % mod)) % mod;
      if (cubeResidues[remainder]) list.push(d);
    }
    highRoots.set(residue, list);
    return list;
  }

  const quartets = [];
  let middlePairs = 0;
  let residueCandidates = 0;
  let firstS = T;
  for (let t = 1; t <= T; t++) {
    // As t grows, the first s with s^3+t^3 > minSum decreases monotonically.
    while (firstS > 1 && cube(firstS - 1) + cube(t) > minSum) firstS--;
    for (let s = firstS; s < t; s++) {
      const sum = cube(s) + cube(t);
      if (sum <= minSum) throw Error("middle-pair lower bound");
      middlePairs++;
      for (const d of candidates(sum % mod)) {
        const remainder = sum - cube(d);
        if (remainder <= 0) break;
        residueCandidates++;
        const a = exactRoots.get(remainder);
        if (a !== undefined && a < s) quartets.push([a, s, t, d]);
      }
    }
  }

  // Independent compatibility check over unordered pairs of exact quartets.
  let hookPairs = 0;
  let plusPairs = 0;
  for (let i = 0; i < quartets.length; i++) {
    const q = quartets[i];
    for (let j = 0; j < i; j++) {
      const p = quartets[j];
      const shared = p.filter(n => q.includes(n)).length;
      if (shared === 1 && p[0] === q[0]) plusPairs++;
      if (shared === 2 && p[3] === q[3] &&
          (p[1] === q[1] || p[1] === q[2] || p[2] === q[1] || p[2] === q[2])) hookPairs++;
    }
  }
  quartets.sort((x, y) => x[2] - y[2] || x[1] - y[1] || x[0] - y[0] || x[3] - y[3]);
  return { H, T, middlePairs, residueCandidates, hookPairs, plusPairs, quartets };
}

const result = enumerateCubeResidues();
const { quartets, ...counts } = result;
if (process.argv.includes("--quartets")) {
  process.stdout.write("a,s,t,d\n" + quartets.map(q => q.join(",")).join("\n") + "\n");
} else {
  process.stdout.write(JSON.stringify({ ...counts, quartetCount: quartets.length,
    firstQuartet: quartets[0], lastQuartet: quartets.at(-1) }, null, 2) + "\n");
}
