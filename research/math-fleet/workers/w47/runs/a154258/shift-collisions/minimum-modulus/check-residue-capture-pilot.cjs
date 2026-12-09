"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function verifyCapturePilot(inputs, sha256) {
  function arrayBody(source, marker) {
    const start = source.indexOf(marker);
    if (start < 0) throw Error("Missing source declaration " + marker);
    const bodyStart = start + marker.length;
    const end = source.indexOf("\n]", bodyStart);
    if (end < 0) throw Error("Missing array terminator");
    return source.slice(bodyStart, end);
  }
  function naturals(body) {
    return body.split(",").map(value => BigInt(value.trim()));
  }
  function gcd(a, b) {
    while (b !== 0n) {
      const remainder = a % b;
      a = b;
      b = remainder;
    }
    return a;
  }
  function fibonacci(n) {
    if (n === 0) return [0n, 1n];
    const [a, b] = fibonacci(Math.floor(n / 2));
    const c = a * (2n * b - a);
    const d = a * a + b * b;
    return n % 2 ? [d, c + d] : [c, d];
  }
  function bitMask(indices) {
    return indices.reduce((mask, index) => mask | (1n << BigInt(index)), 0n);
  }
  const values = naturals(arrayBody(inputs.sample, "def valueTable : Array Nat := #[\n"));
  const residual = naturals(arrayBody(inputs.anchor, "private def residualTable : Array Nat := #[\n"));
  const factors = JSON.parse("[" + arrayBody(inputs.anchor,
    "private def factorTable : Array (List Nat) := #[\n") + "]");
  const closureMatch = inputs.anchor.match(/def closure : Finset Nat :=\s*\(\[([\s\S]*?)\]\s*: List Nat\)\.toFinset/);
  if (!closureMatch) throw Error("Missing closure declaration");
  const closure = naturals(closureMatch[1]);
  const choices = new Map([...inputs.anchor.matchAll(/if divisor = (\d+) then (\d+) else/g)]
    .map(match => [match[1], Number(match[2])]));
  const maskSource = arrayBody(inputs.profiles,
    "private def profileMasks : Array (Finset Nat) := #[\n");
  const masks = [...maskSource.matchAll(/\{([^}]*)\}/g)]
    .map(match => bitMask(match[1].split(",").filter(x => x.trim()).map(Number)));
  const labels = arrayBody(inputs.profiles,
    "private def profileLabels : Array Int := #[\n").split(",").map(Number);
  const original = [9n, 14n, 17n, 22n, 30n, 59n];
  for (let n = 6; n <= 192; n++) {
    const a = fibonacci(n)[0];
    original.push(a * a + fibonacci(2 * n - 1)[0]);
    if (n % 3 === 1) original.push(a * a + fibonacci(2 * n - 3)[0]);
  }
  if (values.length !== 255 || residual.length !== 255 || factors.length !== 255 ||
      masks.length !== 5148 || labels.length !== 5148 ||
      new Set(values.map(String)).size !== 255 ||
      values.some((value, index) => value !== original[index])) {
    throw Error("Finite source dimensions or Fibonacci binding failed");
  }
  let smallFactors = 0;
  for (let index = 0; index < values.length; index++) {
    let product = residual[index];
    for (const factor of factors[index]) {
      if (!Number.isInteger(factor) || factor <= 0 || factor >= 3000) {
        throw Error("Small factor bound failed");
      }
      product *= BigInt(factor);
      smallFactors++;
    }
    const difference = values[0] > values[index]
      ? values[0] - values[index] : values[index] - values[0];
    if (product !== difference || (residual[index] === 0n) !== (index === 0)) {
      throw Error("Exact factorization or unique zero failed");
    }
  }
  const closureSet = new Set(closure.map(String));
  if (closureSet.size !== closure.length || !closureSet.has("0")) {
    throw Error("Invalid closure");
  }
  let closurePairs = 0;
  let captured = 0;
  let smallClasses = 0;
  for (const divisor of closure) {
    for (const value of residual) {
      if (!closureSet.has(String(gcd(value, divisor)))) throw Error("Closure failure");
      closurePairs++;
    }
    if (divisor <= 1n) continue;
    const indices = residual.flatMap((value, index) => value % divisor === 0n ? [index] : []);
    if (indices.length <= 2) {
      smallClasses++;
      continue;
    }
    const choice = choices.get(String(divisor));
    if (choice === undefined || choice < 0 || choice >= 5148 ||
        labels[choice] >= 0 || masks[choice] !== bitMask(indices)) {
      throw Error("Original negative profile mismatch");
    }
    captured++;
  }
  const primeThree = [0, 1, 2].map(residueClass => {
    const indices = values.flatMap((value, index) =>
      value % 3n === BigInt(residueClass) ? [index] : []);
    const choice = residueClass === 0 ? 0 : residueClass === 1 ? 2 : 1;
    if (labels[choice] !== 3 || masks[choice] !== bitMask(indices)) {
      throw Error("Original positive profile mismatch");
    }
    return { residue: residueClass, choice, card: indices.length };
  });
  if (closure.length !== 262 || choices.size !== 25 || captured !== 25) {
    throw Error("Unexpected anchor-zero certificate dimensions");
  }
  return {
    values: values.length,
    distinct_values: new Set(values.map(String)).size,
    exact_factorizations: factors.length,
    small_factor_entries: smallFactors,
    closure_values: closure.length,
    closure_pairs_checked: closurePairs,
    captured_negative_profiles: captured,
    other_positive_divisors_with_at_most_two_hits: smallClasses,
    prime_three_classes: primeThree,
    source_sha256: Object.fromEntries(Object.entries(inputs).map(
      ([name, source]) => [name, sha256(source)])),
    native_status: "pending"
  };
}

const directory = process.argv[2] || __dirname;
const filenames = {
  sample: "TenFactorSampleValues.lean",
  anchor: "TenFactorAnchor000.lean",
  profiles: "TenFactorDataDefinitions.lean",
  small_prime: "TenFactorSmallPrimePilot.lean"
};
const inputs = Object.fromEntries(Object.entries(filenames).map(
  ([name, filename]) => [name, fs.readFileSync(path.join(directory, filename), "utf8")]));
const sha256 = text => crypto.createHash("sha256").update(text, "utf8").digest("hex");
console.log(JSON.stringify(verifyCapturePilot(inputs, sha256), null, 2));
