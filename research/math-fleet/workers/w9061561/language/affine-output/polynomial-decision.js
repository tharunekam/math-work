// Decide finiteness for a prescribed decimal polynomial output or output index.
// node polynomial-decision.js output 0 1       means Q(X) = X
// node polynomial-decision.js index 0 1 0 1    means S(X) = X + X^3
// Insert --all after the mode to list all eventual families.
// The Dec 4 inverse-output construction supplied the earlier integral plateau
// search; see POLYNOMIAL_OUTPUT_DECISION.md for its generalization and proof.
"use strict";

function coefficients(values) {
  const result = values.map(BigInt);
  while (result.length > 1 && result[result.length - 1] === 0n) result.pop();
  return result.length ? result : [0n];
}

function multiply(left, right) {
  const result = Array(left.length + right.length - 1).fill(0n);
  for (let i = 0; i < left.length; i++)
    for (let j = 0; j < right.length; j++) result[i + j] += left[i] * right[j];
  return result;
}

function evaluate(poly, x) {
  let value = 0n;
  for (let i = poly.length - 1; i >= 0; i--) value = value * x + poly[i];
  return value;
}

function isqrt(n) {
  if (n < 0n) throw new Error("negative radicand");
  if (n < 2n) return n;
  let r = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (r + n / r) / 2n;
    if (next >= r) return r;
    r = next;
  }
}

function* inverseWord(start, word) {
  const stack = [{pos: 0, last: start, emitted: 0n}];
  while (stack.length) {
    const state = stack.pop();
    if (state.pos === word.length) {
      yield {start, end: state.last, emitted: state.emitted};
      continue;
    }
    const gap = Number(word[state.pos]);
    const choices = gap ? [state.last + gap, state.last - gap] : [state.last];
    for (const digit of choices) {
      if (digit >= 0 && digit <= 9) stack.push({
        pos: state.pos + 1, last: digit, emitted: state.emitted * 10n + BigInt(digit)
      });
    }
  }
}

// Words are in descending degree. A zero gap repeats the preceding digit.
function* inversePaths(words, leading) {
  const iters = [inverseWord(leading, words[0])];
  const path = [];
  while (iters.length) {
    const level = iters.length - 1;
    const next = iters[level].next();
    if (next.done) {
      iters.pop();
      continue;
    }
    path[level] = next.value;
    if (level + 1 === words.length) yield path.slice();
    else iters.push(inverseWord(next.value.end, words[level + 1]));
  }
}

function radicand(words, path, leading) {
  const d = words.length - 1;
  const A = 8n * BigInt(leading) * 10n ** BigInt(words[0].length);
  const B = Array(d + 1).fill(0n);
  B[d] = 72n * path[0].emitted - A;
  B[0] += 9n;
  for (let level = 1; level <= d; level++) {
    const i = d - level, p = BigInt(path[level].start);
    B[i + 1] += 8n * p;
    B[i] += 72n * path[level].emitted - 8n * p * 10n ** BigInt(words[level].length);
  }
  return {A, B};
}

function gcd(a, b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b) [a, b] = [b, a % b];
  return a;
}

// Return s if numerator / denominator = 10^s exactly.
function tenExponent(numerator, denominator) {
  if (numerator <= 0n) return null;
  const g = gcd(numerator, denominator);
  let a = numerator / g, b = denominator / g, s = 0;
  while (a % 10n === 0n) { a /= 10n; s++; }
  while (b % 10n === 0n) { b /= 10n; s--; }
  return a === 1n && b === 1n ? s : null;
}

// Coefficients of the Taylor square root of B up to degree d. For i>=1
// the i-th coefficient is N[i] / (2*r0)^(2*i-1), all computed exactly.
function squareIdentities(A, B) {
  const d = B.length - 1;
  if (B[0] <= 0n) return [];
  const r0 = isqrt(B[0]);
  if (r0 * r0 !== B[0]) return [];
  const base = 2n * r0;
  const powers = [1n];
  for (let i = 1; i <= 2 * d; i++) powers.push(powers[i - 1] * base);
  const N = [r0];
  for (let i = 1; i <= d; i++) {
    let v = B[i] * powers[2 * i - 2];
    for (let k = 1; k < i; k++) v -= N[k] * N[i - k];
    N.push(v);
  }

  const found = [];
  for (let j = d; j <= 2 * d; j++) {
    const t = Math.floor(j / 2);
    // Below degree j the candidate is the Taylor square root of B. Its
    // coefficients above t must vanish. Above deg(B), a genuine leading
    // square also needs even degree and a zero penultimate coefficient.
    if (j > d && (j % 2 || !N[t] || (j - 1 > d && N[t - 1] !== 0n))) continue;
    let tailVanishes = true;
    for (let k = t + 1; k < j && k <= d; k++) {
      if (N[k] !== 0n) { tailVanishes = false; break; }
    }
    if (!tailVanishes) continue;
    const denominator = t ? powers[2 * t - 1] : 1n;
    const numerators = [r0 * denominator];
    for (let i = 1; i <= t; i++) numerators.push(N[i] * powers[2 * (t - i)]);
    const square = multiply(numerators, numerators);
    const denSquare = denominator * denominator;
    let coefficient = 0n, match = true;
    for (let i = 0; i <= 2 * d; i++) {
      const diff = (square[i] ?? 0n) - (B[i] ?? 0n) * denSquare;
      if (i === j) coefficient = diff;
      else if (diff !== 0n) { match = false; break; }
    }
    if (!match) continue;
    const s = tenExponent(coefficient, A * denSquare);
    if (s === null || (j === d && s < 1)) continue;
    const factor = numerators.reduce(gcd, denominator);
    found.push({j, s, denominator: denominator / factor,
      numerators: numerators.map(r => r / factor)});
  }
  return found;
}

function materialize(words, leading, emittedWords, K, h) {
  let digits = String(leading).repeat(h) + emittedWords[0];
  for (let i = 1; i < words.length; i++) {
    const last = digits[digits.length - 1];
    digits += last.repeat(K - words[i].length) + emittedWords[i];
  }
  return BigInt(digits);
}

function difference(n) {
  const str = String(n);
  let result = 0n;
  for (let i = 1; i < str.length; i++) {
    result = result * 10n + BigInt(Math.abs(str.charCodeAt(i) - str.charCodeAt(i - 1)));
  }
  return result;
}

function decideOutput(input, allFamilies = false) {
  const Q = coefficients(input), d = Q.length - 1;
  if (!d) return {status: "FINITE", reason: "fixed output"};
  if (Q[d] < 0n) return {status: "FINITE", reason: "eventually negative output"};
  if (Q.some(x => x < 0n)) return {status: "FINITE", reason: "borrowed-block theorem"};
  const words = Q.slice().reverse().map(String);
  const minK = words.slice(1).reduce((v, word) => Math.max(v, word.length + 1), 1);
  let paths = 0n;
  const families = [];
  for (let leading = 1; leading <= 9; leading++) {
    for (const path of inversePaths(words, leading)) {
      paths++;
      const {A, B} = radicand(words, path, leading);
      const identities = squareIdentities(A, B);
      if (!identities.length) continue;
      for (const {j, s, denominator, numerators} of identities) {
        const K = Math.max(minK, j > d ? Math.ceil((1 - s) / (j - d)) : 0);
        const h = (j - d) * K + s;
        const emitted = path.map((p, i) => String(p.emitted).padStart(words[i].length, "0"));
        const x = 10n ** BigInt(K);
        const m = materialize(words, leading, emitted, K, h);
        const root = evaluate(numerators, x);
        const square = 9n * (8n * m + 1n);
        const n = (isqrt(8n * m + 1n) - 1n) / 2n;
        if (root * root !== square * denominator * denominator ||
            n * (n + 1n) / 2n !== m || difference(m) !== evaluate(Q, x))
          throw new Error("constructed certificate failed its literal check");
        const family = {j, s, leading, emitted,
          radicand_A: String(A), radicand_B: B.map(String),
          root_numerators: numerators.map(String), root_denominator: String(denominator),
          first_certified_K: K, sample: {K, h, input_index: String(n), input: String(m),
            output: String(difference(m))}};
        if (!allFamilies) return {status: "INFINITE", paths_visited: String(paths), ...family};
        families.push(family);
      }
    }
  }
  if (families.length) return {status: "INFINITE", paths: String(paths), families};
  return {status: "FINITE", reason: "all inverse paths exhausted", paths: String(paths)};
}

function decideIndices(input, allFamilies = false) {
  const S = coefficients(input);
  if (S.length === 1 || S[S.length - 1] < 0n)
    return {status: "FINITE", reason: "finitely many nonnegative index values"};
  const scaled = S.map((a,i) => a * 10n ** BigInt(i));
  const square = multiply(scaled, scaled);
  const Q = square.map((v,i) => (v + (scaled[i] ?? 0n)) / 2n);
  // S(10X)(S(10X)+1)/2 has integer coefficients. K here means original k=K+1.
  return {original_exponent_offset: 1, ...decideOutput(Q, allFamilies)};
}

if (typeof module !== "undefined") module.exports = {
  decideOutput, decideIndices, inverseWord, inversePaths, radicand, squareIdentities,
  multiply, evaluate, materialize, difference, isqrt, tenExponent
};
if (typeof require !== "undefined" && require.main === module) {
  const [mode, ...args] = process.argv.slice(2);
  const allFamilies = args[0] === "--all";
  if (allFamilies) args.shift();
  if (!["output", "index"].includes(mode) || !args.length ||
      args.some(x => !/^[+-]?\d+$/.test(x))) {
    console.error("Usage: node polynomial-decision.js (output|index) [--all] a0 a1 ... ad");
    process.exitCode = 2;
  } else {
    const solve = mode === "output" ? decideOutput : decideIndices;
    console.log(JSON.stringify(solve(args, allFamilies), null, 2));
  }
}
