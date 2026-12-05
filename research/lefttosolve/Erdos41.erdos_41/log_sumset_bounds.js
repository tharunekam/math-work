"use strict";

// Reuse the exact integer enclosures for C1, B(1/3,1/3), and interval roots.
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const prior = fs.readFileSync(path.join(__dirname, "stationary_mean_price_bounds.js"), "utf8");
const api = vm.runInNewContext(prior + "\n;({ S, ceil, integer, rational, add, mul, div, power, root, display, verify })");
const { S, integer, rational, add, mul, div, power, root, display } = api;

function verifyLogSumset() {
  const priorBounds = api.verify();
  function parseEndpoint(s) { return BigInt(s.replace(".", "")); }
  const C1 = priorBounds.nonproduct_model.map(parseEndpoint);
  const beta = priorBounds.beta_third.map(parseEndpoint);
  function subtract(a, b) {
    if (a[0] < b[1]) throw Error("nonpositive interval difference");
    return [a[0] - b[1], a[1] - b[0]];
  }
  // Machin's identity, with the alternating-series remainder enclosed by
  // consecutive partial sums. All intermediate intervals are nonnegative.
  function arctanInv(q) {
    const s = rational(1, q);
    let term = s, total = integer(0);
    for (let n = 0; n < 40; n++) {
      total = n % 2 ? subtract(total, term) : add(total, term);
      term = mul(term, rational(2*n+1, (2*n+3)*q*q));
    }
    return [total[0], total[1] + term[1]];
  }
  const pi = subtract(mul(integer(16), arctanInv(5)), mul(integer(4), arctanInv(239)));
  const J = root(mul(integer(6), C1), 2);
  const C = div(mul(integer(2), pi), root(integer(3), 2));
  const I = mul(integer(3), J);
  const d0 = div(integer(1), mul(integer(3), root(C1, 3)));
  const critY2 = add(integer(3), mul(integer(2), root(integer(3), 2)));
  const ratioSquared = div(mul(mul(rational(8,9), power(pi,3)),
      mul(root(critY2,2),subtract(critY2,integer(3)))),
      power(subtract(critY2,integer(1)),2));
  const ratio = root(ratioSquared,2);
  const monotoneCutoff = div(mul(integer(2), power(C,2)), I);
  const c = rational(20,7);
  if (ratio[1] >= c[0] || c[1] >= monotoneCutoff[0]) throw Error("Fourier or monotonicity comparison");
  const triple = div(mul(root(integer(32),6),pi),mul(integer(9),mul(root(integer(3),2),J)));
  const pair = mul(rational(3,4),mul(root(integer(2),6),
      mul(root(beta,2),mul(d0,root(d0,4)))));
  if(triple[1]>=rational(117744,1000000)[0] || pair[1]>=rational(408921,1000000)[0])
    throw Error("density comparison");
  return {decimal_denominator: String(S), fourier_quotient_upper: display(ratio),
    cutoff_2C2_over_I: display(monotoneCutoff), triple_log_density: display(triple),
    pair_log_counting_mean: display(pair)};
}
if(require.main === module) console.log(JSON.stringify(verifyLogSumset(), null, 2));
