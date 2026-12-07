"use strict";

// Check the factorization-free Lean transition against the original decoded
// W114 children. Each distinct prime gives a unique recipe across all uses.
function makeFastAudit() {
  const initial = new Set(["13", "19", "31", "43"]);
  const recipes = new Map();
  const charges = [0, 0, 0];
  let edges = 0;
  let largestTwoExponent = 0;
  function visit(parent, child) {
    const prime = BigInt(child.b);
    const plusOne = prime + 1n;
    let odd = plusOne;
    let twos = 0;
    while (odd % 2n === 0n) {
      odd /= 2n;
      twos++;
    }
    const threes = prime % 9n === 8n ? 2 : prime % 3n === 2n ? 1 : 0;
    if (prime % 27n === 26n || prime <= BigInt(parent.b) || parent.c < threes)
      throw Error("Invalid residue or budget at " + prime);
    const used = [], retained = [];
    for (const factor of parent.X) {
      const value = BigInt(factor);
      (plusOne % value === 0n ? used : retained).push(value.toString());
    }
    retained.push(prime.toString());
    const set = child.X.map(String);
    if (child.level !== parent.level - 1 || child.c !== parent.c - threes ||
        BigInt(child.D) !== BigInt(parent.D) * (1n << BigInt(twos)) ||
        retained.length !== set.length || retained.some((p, i) => p !== set[i]))
      throw Error("Decoded state differs from the original child at " + prime);
    const product = used.reduce((n,s) => n * BigInt(s), 1n);
    if ((1n << BigInt(twos)) * 3n**BigInt(threes) * product !== plusOne)
      throw Error("Support does not exhaust p+1 at " + prime);
    const key = prime.toString(), old = recipes.get(key);
    if (old && (old.twos !== twos || old.threes !== threes || String(old.used) !== String(used)))
      throw Error("Different recipe for the same prime " + prime);
    if (!old) recipes.set(key, {twos, threes, used});
    charges[threes]++;
    largestTwoExponent = Math.max(largestTwoExponent, twos);
    edges++;
  }
  function finish() {
    const ascending = [...recipes.keys()].sort((a,b) => BigInt(a) < BigInt(b) ? -1 : BigInt(a) > BigInt(b) ? 1 : 0);
    const words = new Map();
    const ancestorLengths = {};
    let maximum = {prime: null, word: []};
    let small = 0;
    for (const p of ascending) {
      const ancestors = new Set();
      for (const q of recipes.get(p).used) {
        if (initial.has(q)) continue;
        if (!words.has(q)) throw Error("Missing required earlier prime " + q + " for " + p);
        for (const n of words.get(q)) ancestors.add(n);
      }
      const word = [...ancestors].sort((a,b) => BigInt(a) < BigInt(b) ? -1 : 1);
      word.push(p);
      const available = new Set(initial);
      let budget = 2;
      for (const q of word) {
        const recipe = recipes.get(q);
        budget -= recipe.threes;
        for (const f of recipe.used)
          if (!available.delete(f)) throw Error("Unreachable required support " + f + " for " + q);
        if (budget < 0 || available.has(q)) throw Error("Unreachable ancestor " + q);
        available.add(q);
      }
      if (word.length > 46) throw Error("Original fuel insufficient for " + p);
      words.set(p, word);
      ancestorLengths[word.length] = (ancestorLengths[word.length] || 0) + 1;
      if (word.length > maximum.word.length) maximum = {prime:p, word};
      if (BigInt(p) <= 16777216n) small++;
    }
    return {edges, distinctPrimeRecipes: recipes.size, threeValuations: charges,
      maximumTwoExponent: largestTwoExponent, largestSuccessorPrime: ascending.at(-1),
      primeRecipesAtMost16777216: small, ancestorWordLengths: ancestorLengths,
      longestRequiredWord: maximum};
  }
  return {visit, finish};
}

module.exports = {makeFastAudit};
