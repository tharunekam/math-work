"use strict";

const {buildCatalog} = require("../child-sieve/ordinary-trees.js");

function check(ok, message) {
  if (!ok) throw new Error(message);
}
const SCALE = 10n ** 18n;
function ceil(a, b) {
  return (a + b - 1n) / b;
}
// Alternating Taylor bounds for log(1+x), with rational x in [0,1].
function logBounds(a, b) {
  a = BigInt(a);
  b = BigInt(b);
  const lower = SCALE * (2n*a*b - a*a) / (2n*b*b);
  const upper = ceil(SCALE * (6n*a*b*b - 3n*a*a*b + 2n*a*a*a), 6n*b*b*b);
  return [lower, upper];
}
function tailUpper(smallCount, bound) {
  const B = BigInt(bound);
  // The seven b <= 6 satisfy 53^b <= B, with b=7 the first larger power.
  check(53n ** 6n <= B && B < 53n ** 7n, "terminal cutoff");
  const small = ceil(BigInt(smallCount)*SCALE, B);
  const pure = ceil(14n*(B+1n)*SCALE, B*B) + ceil(3n*SCALE, 53n**7n);
  return ceil((small + pure)*(2n*B-1n), B-1n);
}
function verify() {
  const B = 1000000000000;
  const anchors = [[13,[13,7]], [127,[127]], [421,[421,211]]];
  const catalog = buildCatalog(B, 1783, anchors);
  const expectedRounds = [47,212,335,229,100,46,13,2,0];
  check(catalog.tested === 8810 && catalog.nodes.size === 987, "catalog size");
  check(JSON.stringify(catalog.rounds) === JSON.stringify(expectedRounds), "catalog rounds");
  check(6946816n*1784n > 2n*3475355n*1783n, "compulsory abundancy bound");
  const tail = tailUpper(catalog.nodes.size + 4, B);
  check(tail < 2100000000n, "tail bound");

  const roots = [...catalog.nodes.keys()].filter(q => q > 1783).sort((a,b) => a-b);
  const weight = new Map(roots.map(q => [q, logBounds(1, q)]));
  const target = logBounds(3894, 6946816);
  const chosen = new Set([13,127,211,421]);
  const locked = new Set([13]); // 3 divides m, so 2 already supplies 13.
  const survivors = [];
  const finiteMargins = [];
  function visit(i, lower, upper) {
    if (lower > target[1]) return;
    if (roots[i] > 40000) {
      const available = new Set(chosen);
      for (let j = i; j < roots.length; j++) {
        const q = roots[j];
        if (catalog.children.get(q).every(r => available.has(r) && !locked.has(r))) {
          available.add(q);
          upper += weight.get(q)[1];
        }
      }
      const margin = target[0] - upper;
      // The two exceptional prime-power logarithms total < 10^-18.
      if (margin <= tail + 1n) survivors.push([...chosen].filter(q => q > 1783));
      else finiteMargins.push(margin);
      return;
    }
    const q = roots[i], ch = catalog.children.get(q);
    visit(i+1, lower, upper);
    if (!ch.every(r => chosen.has(r) && !locked.has(r))) return;
    chosen.add(q);
    for (const r of ch) locked.add(r);
    visit(i+1, lower + weight.get(q)[0], upper + weight.get(q)[1]);
    for (const r of ch) locked.delete(r);
    chosen.delete(q);
  }
  visit(0, 0n, 0n);
  const expected = [[3391,8191,13567,27127],[3391,8191,13567,16381],[3391,6781,13567]];
  check(JSON.stringify(survivors) === JSON.stringify(expected), "small profiles");
  const minimumMargin = finiteMargins.reduce((a,b) => a < b ? a : b);
  check(minimumMargin === 1144565261268n, "minimum finite deficit");
  return {bound: B, tested: catalog.tested, roots: catalog.nodes.size,
          rounds: catalog.rounds, finiteDeficits: finiteMargins.length,
          minimumDeficitUnits: String(minimumMargin), tailUpperUnits: String(tail),
          unitsPerNaturalLog: String(SCALE), survivors};
}
if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
