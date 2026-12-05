"use strict";

function verify(row, targetRank = 17) {
  if (targetRank !== 17 && targetRank !== 18) throw Error("supported ranks: 17 and 18");
  if (row.length !== targetRank || row[0] !== 0 ||
      row.some((x,i) => !Number.isSafeInteger(x) || (i && x <= row[i-1]))) {
    throw Error("expected a normalized increasing row of the specified rank");
  }
  const triples = new Set();
  const tight = [];
  let numerator = 0, denominator = 1;
  for (let i = 0; i < row.length; i++) {
    const cube = (i + 1) ** 3;
    if (row[i] * denominator > numerator * cube) {
      numerator = row[i]; denominator = cube;
    }
    for (let j = i; j < row.length; j++) for (let k = j; k < row.length; k++) {
      const t = row[i] + row[j] + row[k];
      if (triples.has(t)) throw Error("equal triple sums at " + t);
      triples.add(t);
    }
  }
  for (let i = 0; i < row.length; i++) {
    if (row[i] * denominator === numerator * (i + 1) ** 3) tight.push(i + 1);
  }
  function gcd(a,b) { return b ? gcd(b,a % b) : a; }
  const factor = gcd(numerator,denominator);
  return {row, price:[numerator/factor,denominator/factor], tight_ranks:tight,
          distinct_unordered_triple_sums:triples.size};
}

if (typeof require !== "undefined" && require.main === module) {
  console.log(JSON.stringify(verify(JSON.parse(process.argv[2]), Number(process.argv[3] || 17)), null, 2));
}
