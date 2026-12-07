function checkIncomingGram() {
  let state = 712588;
  let fingerprint = 14695981039346656037n;
  const prime = 1099511628211n;
  const mask64 = (1n << 64n) - 1n;
  const random = limit => {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return (state >>> 16) % limit;
  };
  const check = (condition, message) => {
    if (!condition) throw new Error(message);
  };
  const combinations = (values, count) => {
    const result = [];
    const visit = (start, chosen) => {
      if (chosen.length === count) {
        result.push(chosen);
        return;
      }
      for (let i = start; i < values.length; i++) {
        visit(i + 1, [...chosen, values[i]]);
      }
    };
    visit(0, []);
    return result;
  };
  let augmentationChecks = 0;
  let pairChecks = 0;
  let principalChecks = 0;
  let largestInteger = 0;
  for (let trial = 0; trial < 1024; trial++) {
    const leftSize = 2 + trial % 3;
    const rightSize = 2 + Math.floor(trial / 3) % 3;
    const size = leftSize + rightSize;
    const vertices = Array.from({length:size}, (_, i) => i);
    const left = vertices.slice(0, leftSize);
    const right = vertices.slice(leftSize);
    const arcs = vertices.map(() => vertices.map(() => false));
    for (const i of left) for (const j of right) {
      if (random(2)) arcs[i][j] = true;
      else arcs[j][i] = true;
    }
    const weights = vertices.map(() => 1 + random(8));
    const outgoing = vertices.map(i => vertices.reduce((sum, j) => sum + (arcs[i][j] ? weights[j] : 0), 0));
    const threshold = 1 + random(19);
    const residuals = outgoing.map(value => Math.max(threshold - value, 0));
    const active = vertices.filter(i => outgoing[i] < threshold);
    const squares = combinations(vertices, 4).filter(quad =>
      quad.filter(i => i < leftSize).length === 2 &&
      quad.every(i => quad.filter(j => arcs[i][j]).length === 1));
    const missing = [];
    for (const square of squares) {
      if (!missing.some(face => face.every(vertex => square.includes(vertex)))) {
        const faces = combinations(square, 3);
        missing.push(faces[random(faces.length)]);
      }
    }
    const coefficient = trial % 2 === 0 ? 6 : 8;
    const directions = Array.from({length:3}, () => vertices.map(() => random(9) - 4));
    const encoded = JSON.stringify({arcs, weights, threshold, missing, coefficient, directions}) + "\n";
    for (let i = 0; i < encoded.length; i++) {
      fingerprint = ((fingerprint ^ BigInt(encoded.charCodeAt(i))) * prime) & mask64;
    }
    const entry = (i, j, full) => {
      let common = 0;
      for (const u of vertices) {
        if (arcs[u][i] && arcs[u][j] && (full || outgoing[u] <= threshold)) common += weights[u];
      }
      if (i === j) return 6 * common;
      let missingPair = 0;
      for (const face of missing) {
        if (face.includes(i) && face.includes(j)) missingPair += weights[face.find(k => k !== i && k !== j)];
      }
      const edgeTerm = (arcs[i][j] ? residuals[i] : 0) + (arcs[j][i] ? residuals[j] : 0);
      return 6 * common - 6 * edgeTerm + coefficient * missingPair;
    };
    for (const direction of directions) {
      let difference = 0;
      for (const i of vertices) for (const j of vertices) {
        difference += direction[i] * direction[j] * (entry(i, j, true) - entry(i, j, false));
      }
      let gramSum = 0;
      for (const u of vertices) if (outgoing[u] > threshold) {
        const sum = vertices.reduce((total, i) => total + (arcs[u][i] ? direction[i] : 0), 0);
        gramSum += 6 * weights[u] * sum * sum;
      }
      check(Number.isSafeInteger(difference) && Number.isSafeInteger(gramSum), "exact integer range");
      check(difference === gramSum && gramSum >= 0, "Gram augmentation identity");
      largestInteger = Math.max(largestInteger, Math.abs(difference), Math.abs(gramSum));
      augmentationChecks++;
    }
    for (const [part, opposite] of [[left,right],[right,left]]) {
      const oppositeMass = opposite.reduce((sum,u) => sum + weights[u],0);
      for (const [i,j] of combinations(part,2)) {
        const incoming = opposite.reduce((sum,u) => sum + (arcs[u][i] && arcs[u][j] ? weights[u] : 0),0);
        const commonOut = opposite.reduce((sum,u) => sum + (arcs[i][u] && arcs[j][u] ? weights[u] : 0),0);
        check(incoming === oppositeMass - outgoing[i] - outgoing[j] + commonOut, "inclusion-exclusion");
        const activeIn = active.reduce((sum,u) => sum + (arcs[u][i] && arcs[u][j] ? weights[u] : 0),0);
        const activeOut = active.reduce((sum,u) => sum + (arcs[i][u] && arcs[j][u] ? weights[u] : 0),0);
        const commonLower = Math.max(0,activeIn,oppositeMass-outgoing[i]-outgoing[j]+activeOut);
        check(commonLower <= incoming, "common incoming lower bound");
        let missingPair = 0;
        let activeMissing = 0;
        for (const face of missing) if (face.includes(i) && face.includes(j)) {
          const value = weights[face.find(k => k !== i && k !== j)];
          missingPair += value;
          if (face.every(vertex => active.includes(vertex))) activeMissing += value;
        }
        check(activeMissing >= 0 && activeMissing <= missingPair, "active marginal lower bound");
        const diagonalI = entry(i,i,true);
        const diagonalJ = entry(j,j,true);
        const offDiagonal = entry(i,j,true);
        check(diagonalI === 6*(oppositeMass-outgoing[i]),"incoming diagonal");
        check(offDiagonal === 6*incoming+coefficient*missingPair,"same-part entry");
        const lowerEntry = 6*commonLower+coefficient*activeMissing;
        check(lowerEntry >= 0 && lowerEntry <= offDiagonal,"entry lower bound");
        const product = diagonalI*diagonalJ;
        check(Number.isSafeInteger(product) && Number.isSafeInteger(offDiagonal*offDiagonal),"exact principal arithmetic");
        largestInteger = Math.max(largestInteger,product,offDiagonal*offDiagonal);
        if (offDiagonal*offDiagonal <= product) {
          check(lowerEntry*lowerEntry <= product,"principal minor lower estimate");
          principalChecks++;
        }
        pairChecks++;
      }
    }
  }
  return {
    scope:"Exact finite diagnostics for incoming-Gram principal-minor necessary conditions",
    integer_instances:1024,
    gram_augmentation_checks:augmentationChecks,
    common_neighbour_and_marginal_checks:pairChecks,
    nonnegative_principal_minor_lower_bound_checks:principalChecks,
    largest_checked_integer:largestInteger,
    instance_fingerprint_fnv1a64:fingerprint.toString(16).padStart(16,"0")
  };
}
console.log(JSON.stringify(checkIncomingGram(), null, 2));
