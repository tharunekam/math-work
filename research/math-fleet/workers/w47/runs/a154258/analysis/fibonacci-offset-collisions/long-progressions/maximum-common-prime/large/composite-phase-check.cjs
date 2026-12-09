function replayCompositePhases(limit) {
  const fibonacciMod = (index, modulus) => {
    let first = 0;
    let second = 1 % modulus;
    for (let position = 0; position < index; position++) {
      [first, second] = [second, (first + second) % modulus];
    }
    return first;
  };
  const gcd = (first, second) => {
    while (second !== 0) [first, second] = [second, first % second];
    return first;
  };
  const rows = [];
  for (let modulus = 1; modulus <= limit; modulus++) {
    let first = 0;
    let second = 1 % modulus;
    let rank = 0;
    for (let index = 1; index <= modulus * modulus + 1; index++) {
      if (second === 0) {
        rank = index;
        break;
      }
      [first, second] = [second, (first + second) % modulus];
    }
    if (rank === 0) throw Error("Missing positive zero rank for " + modulus);
    const stepRank = rank / gcd(rank, 6);
    const parameter = 3 * stepRank - 2;
    const firstOffset = fibonacciMod(6 * parameter + 11, modulus);
    const squareRoot = fibonacciMod(3 * parameter + 4, modulus);
    const secondary = (firstOffset + squareRoot * squareRoot) % modulus;
    rows.push({modulus, rank, stepRank, secondary, collapsed: secondary === 2 % modulus});
  }
  const byModulus = new Map(rows.map(row => [row.modulus, row]));
  let componentChecks = 0;
  for (const row of rows) {
    let remaining = row.modulus;
    const factors = [];
    for (let prime = 2; prime * prime <= remaining; prime++) {
      if (remaining % prime !== 0) continue;
      let power = 1;
      while (remaining % prime === 0) {
        remaining /= prime;
        power *= prime;
      }
      factors.push({prime, power});
    }
    if (remaining > 1) factors.push({prime: remaining, power: remaining});
    let combinedRank = 1;
    let predictedCollapse = true;
    for (const {prime, power} of factors) {
      const local = byModulus.get(power);
      combinedRank = combinedRank / gcd(combinedRank, local.stepRank) * local.stepRank;
      const quotient = row.stepRank / local.stepRank;
      if (!Number.isInteger(quotient)) throw Error("Nonintegral rank quotient for " + row.modulus);
      const predicted = quotient % 2 === 0 ? 2 % power : local.secondary;
      if (row.secondary % power !== predicted) throw Error("Phase mismatch for " + row.modulus + " modulo " + power);
      const localRule = prime === 2 ? power !== 8 : prime === 3 ? power === 3 : false;
      if (local.collapsed !== localRule) throw Error("Prime-power collapse mismatch for " + power);
      if (predicted !== 2 % power) predictedCollapse = false;
      componentChecks++;
    }
    if (combinedRank !== row.stepRank) throw Error("LCM rank mismatch for " + row.modulus);
    if (predictedCollapse !== row.collapsed) throw Error("Collapse mismatch for " + row.modulus);
  }
  const examples = [8, 16, 24, 32, 40, 80, 112, 144, 288];
  return {
    modulusLimit: limit,
    componentChecks,
    collapsedModuli: rows.filter(row => row.collapsed).length,
    examples: rows.filter(row => examples.includes(row.modulus)),
    arithmetic: "All indices, modular products, ranks, and loop bounds are exact JavaScript integers for limit 3000."
  };
}

console.log(JSON.stringify(replayCompositePhases(3000), null, 2));
