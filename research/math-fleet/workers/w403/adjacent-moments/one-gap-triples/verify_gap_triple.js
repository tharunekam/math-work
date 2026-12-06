"use strict";

function add(a, b) {
  const out = Array(Math.max(a.length, b.length)).fill(0n);
  for (let i = 0; i < out.length; i++) out[i] = (a[i] || 0n) + (b[i] || 0n);
  return trim(out);
}
function neg(a) { return a.map(x => -x); }
function sub(a, b) { return add(a, neg(b)); }
function scale(a, n) { return trim(a.map(x => x * n)); }
function mul(a, b) {
  const out = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++)
    for (let j = 0; j < b.length; j++) out[i+j] += a[i] * b[j];
  return trim(out);
}
function trim(a) {
  while (a.length > 1 && a[a.length-1] === 0n) a.pop();
  return a;
}
function compose(a, b) {
  let out = [0n];
  for (let i = a.length - 1; i >= 0; i--) out = add(mul(out, b), [a[i]]);
  return out;
}
function equal(a, b) {
  a = trim(a.slice());
  b = trim(b.slice());
  return a.length === b.length && a.every((x, i) => x === b[i]);
}
function check(condition, label) {
  if (!condition) throw new Error(label);
}
function insertPolynomial(q, w) {
  return d => add(q(d), scale(mul(w, q(d+1)), BigInt(d)));
}
function possible(fuel, q, exponent, target, count) {
  count.nodes++;
  if (fuel === 0) return true;
  if (target === q(1)) return true;
  const weight = 1n << BigInt(exponent);
  if (target < q(1) || (target-q(1)) % weight !== 0n) return false;
  return possible(fuel-1, q, exponent+1, target, count) ||
    possible(fuel-1, d => q(d)+BigInt(d)*weight*q(d+1), exponent+1, target, count);
}
function exactGreedy(target) {
  let q = () => 1n;
  let least = 1;
  const exponents = [];
  while (q(1) < target) {
    let difference = target-q(1);
    let exponent = 0;
    while (difference % 2n === 0n) {
      difference /= 2n;
      exponent++;
    }
    check(exponent >= least, "greedy exponent order");
    const old = q;
    const weight = 1n << BigInt(exponent);
    q = d => old(d)+BigInt(d)*weight*old(d+1);
    exponents.push(exponent);
    least = exponent+1;
  }
  return { exponents, value: q(1).toString(), exceeds: q(1) > target };
}
function verify() {
  const M = [0n, 1n];
  const q0 = () => [1n];
  const target = insertPolynomial(insertPolynomial(insertPolynomial(q0, M),
    scale(M, 2n)), scale(M, 8n))(3);
  const q1 = insertPolynomial(q0, M);
  const q2 = insertPolynomial(q1, scale(M, 32n));
  check(equal(target, [1n, 33n, 312n, 960n]), "exceptional polynomial");
  check(equal(q1(1), [1n, 1n]), "first ordinary value");
  check(equal(q1(2), [1n, 2n]), "first ordinary second row");
  check(equal(q2(1), [1n, 33n, 64n]), "second ordinary value");
  check(equal(q2(2), [1n, 66n, 192n]), "second ordinary second row");
  check(equal(sub(target, q0(1)),
    mul(M, [33n, 312n, 960n])), "first forced exponent");
  check(equal(compose(sub(target, q1(1)), [0n, 8n]),
    mul([0n, 256n], [1n, 78n, 1920n])), "second forced exponent after M=8K");
  check(equal(sub(target, q2(1)), mul([0n, 0n, 8n], [31n, 120n])),
    "third forced exponent");
  const positive = compose(sub(q2(2), [31n, 120n]), [1n, 1n]);
  check(equal(positive, [108n, 330n, 192n]), "positive overshoot factor");
  check(positive[0] > 0n && positive.every(x => x >= 0n), "uniform overshoot");
  const cases = [];
  for (const [exponent, fuel] of [[0, 1], [1, 9], [2, 15]]) {
    const weight = 1n << BigInt(exponent);
    const value = compose(target, [weight])[0];
    const count = {nodes: 0};
    const result = possible(fuel, () => 1n, 1, value, count);
    check(result === false, "finite decoder rejection");
    const greedy = exponent === 0 ? {parity_obstruction: true} : exactGreedy(value);
    if (exponent > 0) check(greedy.exceeds, "finite greedy overshoot");
    cases.push({exponent, fuel, target: value.toString(), nodes: count.nodes, ...greedy});
  }
  return {
    result: "pass",
    prior_result: {"author":"YizhiJiao","pull_request":"https://github.com/lefttosolve2/open-math-agents/pull/141573","merged_at":"2026-12-03T09:45:09Z","merge_commit":"d730f820cfdee1629b4d7fc298ae789751ba64a3","canonical_ref":"7e7cb23d59b48538574771f28c13af1e6cad4138","path":"reductions/oeis-a359795.R1.H2.R2.lean","blob":"45af51f5f5caf563e1d6f91e432cab875ee71006","sha256":"90d6e705f4ee4a8990f9b0d40ee6ff0f1f0b400358df5102fa2f7b30f58cf09c","theorem":"OMA.R_oeis_a359795_R1_H2_R2.Triples.tripleRange","scope":"Every finite S and a+2 <= c <= 5*a+11, exceptional T={a,a+1,c}"},
    arithmetic: "Exact integer polynomial identities and conservative finite decoder",
    coefficient_order: "Ascending powers of M",
    target: target.map(String),
    second_prefix: q2(1).map(String),
    second_row: q2(2).map(String),
    overshoot_factor_after_M_equals_one_plus_z: positive.map(String),
    finite_cases: cases,
    infinite_range: "R >= 3, M = 2^R = 8K, forced exponents R, R+5, 2R+3",
    proof_source_kernel_status: "pending"
  };
}

console.log(JSON.stringify(verify(), null, 2));

