"use strict";

function gcd(first, second) {
  while (second !== 0n) {
    const remainder = first % second;
    first = second;
    second = remainder;
  }
  return first;
}

function sampleValues(endpoint) {
  const fibonacci = [0n, 1n];
  for (let index = 2; index <= 2 * endpoint; index += 1) {
    fibonacci.push(fibonacci[index - 1] + fibonacci[index - 2]);
  }
  const values = [9n, 14n, 17n, 22n, 30n, 59n];
  for (let index = 6; index <= endpoint; index += 1) {
    values.push(fibonacci[index] ** 2n + fibonacci[2 * index - 1]);
    if (index % 3 === 1) {
      values.push(fibonacci[index] ** 2n + fibonacci[2 * index - 3]);
    }
  }
  return values;
}

function primesBelow(cutoff) {
  const primes = [];
  for (let candidate = 2; candidate < cutoff; candidate += 1) {
    if (primes.every(prime => candidate % prime !== 0)) {
      primes.push(candidate);
    }
  }
  return primes;
}

function classMask(values, divisor) {
  let mask = 0n;
  let card = 0;
  for (let index = 0; index < values.length; index += 1) {
    if (values[index] % divisor === 0n) {
      mask |= 1n << BigInt(index);
      card += 1;
    }
  }
  return { mask: mask.toString(16), card };
}

function buildCapture(profiles) {
  const original = sampleValues(profiles.endpoint);
  const primes = primesBelow(profiles.cutoff);
  const count = original.length;
  if (count !== profiles.N || new Set(original.map(String)).size !== count) {
    throw Error("The sample must have the specified number of distinct values");
  }
  const differences = Array.from({ length: count }, () => Array(count).fill(0n));
  const factorizations = [];
  for (let first = 0; first < count; first += 1) {
    for (let second = 0; second < first; second += 1) {
      let residual = original[first] - original[second];
      if (residual < 0n) residual = -residual;
      const factors = [];
      for (const prime of primes) {
        const divisor = BigInt(prime);
        while (residual % divisor === 0n) {
          factors.push(prime);
          residual /= divisor;
        }
      }
      differences[first][second] = residual;
      differences[second][first] = residual;
      factorizations.push({ i: first, j: second, factors, residual: String(residual) });
    }
  }
  const negative = new Map();
  profiles.options.forEach((option, choice) => {
    if (option.label < 0) negative.set(option.m, choice);
  });
  const anchors = differences.map((values, anchor) => {
    const closure = new Set([0n]);
    for (const value of [...new Set(values)].reverse()) {
      for (const previous of [...closure]) closure.add(gcd(value, previous));
    }
    const sorted = [...closure].sort((first, second) => first < second ? -1 : first > second ? 1 : 0);
    const captured = [];
    for (const divisor of sorted) {
      if (divisor <= 1n) continue;
      const found = classMask(values, divisor);
      if (found.card < 3) continue;
      const choice = negative.get(found.mask);
      if (choice === undefined) throw Error("Uncaptured class at anchor " + anchor);
      captured.push({ gcd: String(divisor), choice, mask: found.mask, card: found.card });
    }
    return {
      anchor,
      values: values.map(String),
      gcd_values: sorted.map(String),
      profiles: captured
    };
  });
  return {
    endpoint: profiles.endpoint,
    cutoff: profiles.cutoff,
    values: original.map(String),
    primes,
    factorizations,
    anchors
  };
}

function verifyCapture(profiles, capture) {
  const original = sampleValues(profiles.endpoint);
  const count = original.length;
  if (JSON.stringify(capture.values) !== JSON.stringify(original.map(String))) {
    throw Error("Sample mismatch");
  }
  if (JSON.stringify(capture.primes) !== JSON.stringify(primesBelow(profiles.cutoff))) {
    throw Error("Prime list mismatch");
  }
  if (capture.factorizations.length !== count * (count - 1) / 2) {
    throw Error("Incomplete difference factorization witnesses");
  }
  const differences = Array.from({ length: count }, () => Array(count).fill(0n));
  let cursor = 0;
  let factorEntries = 0;
  let maximumFactors = 0;
  for (let first = 0; first < count; first += 1) {
    for (let second = 0; second < first; second += 1) {
      const witness = capture.factorizations[cursor++];
      if (witness.i !== first || witness.j !== second) throw Error("Difference order mismatch");
      const residual = BigInt(witness.residual);
      if (residual <= 0n) throw Error("Nonpositive off-diagonal residual");
      let product = residual;
      for (const factor of witness.factors) {
        if (!Number.isSafeInteger(factor) || factor <= 0 || factor >= profiles.cutoff) {
          throw Error("Factor bound failure");
        }
        product *= BigInt(factor);
      }
      let expected = original[first] - original[second];
      if (expected < 0n) expected = -expected;
      if (product !== expected) throw Error("Exact difference factorization failed");
      differences[first][second] = residual;
      differences[second][first] = residual;
      factorEntries += witness.factors.length;
      maximumFactors = Math.max(maximumFactors, witness.factors.length);
    }
  }
  if (capture.anchors.length !== count) throw Error("Missing anchor");
  let closurePairs = 0;
  let closureValues = 0;
  let maximumClosure = 0;
  let matchedClasses = 0;
  for (let anchor = 0; anchor < count; anchor += 1) {
    const witness = capture.anchors[anchor];
    const values = differences[anchor];
    if (witness.anchor !== anchor || JSON.stringify(witness.values) !== JSON.stringify(values.map(String))) {
      throw Error("Anchor difference mismatch");
    }
    const closure = new Set(witness.gcd_values.map(BigInt));
    if (closure.size !== witness.gcd_values.length || !closure.has(0n)) {
      throw Error("Invalid finite gcd closure");
    }
    for (const divisor of closure) {
      for (const value of new Set(values)) {
        if (!closure.has(gcd(divisor, value))) throw Error("Gcd closure failure");
        closurePairs += 1;
      }
    }
    const expected = [];
    for (const divisor of witness.gcd_values.map(BigInt)) {
      if (divisor <= 1n) continue;
      const found = classMask(values, divisor);
      if (found.card < 3) continue;
      expected.push({ gcd: String(divisor), mask: found.mask, card: found.card });
    }
    if (expected.length !== witness.profiles.length) throw Error("Incomplete captured gcd classes");
    expected.forEach((found, index) => {
      const record = witness.profiles[index];
      const profile = profiles.options[record.choice];
      if (record.gcd !== found.gcd || record.mask !== found.mask || record.card !== found.card ||
          !profile || profile.label >= 0 || profile.m !== found.mask || profile.n !== found.card) {
        throw Error("Exact large-prime class does not match its global profile");
      }
    });
    matchedClasses += expected.length;
    closureValues += closure.size;
    maximumClosure = Math.max(maximumClosure, closure.size);
  }
  return {
    anchors: count,
    difference_factorizations: cursor,
    small_factor_entries: factorEntries,
    maximum_factors_per_difference: maximumFactors,
    closure_values: closureValues,
    max_closure: maximumClosure,
    matched_large_classes: matchedClasses,
    closure_pairs_checked: closurePairs,
    negative_profiles: profiles.options.filter(option => option.label < 0).length
  };
}

function captureFiles(capture) {
  const files = {};
  for (let start = 0; start < capture.factorizations.length; start += 4096) {
    const index = String(Math.floor(start / 4096)).padStart(2, "0");
    files["capture/factorizations-" + index + ".json"] =
      JSON.stringify(capture.factorizations.slice(start, start + 4096)) + "\n";
  }
  for (let start = 0; start < capture.anchors.length; start += 17) {
    const index = String(Math.floor(start / 17)).padStart(2, "0");
    files["capture/anchors-" + index + ".json"] =
      JSON.stringify(capture.anchors.slice(start, start + 17)) + "\n";
  }
  return files;
}

module.exports = { buildCapture, verifyCapture, captureFiles };

if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const crypto = require("node:crypto");
  const profilesPath = process.argv[2] || path.join(__dirname, "ten-factor-profiles.json");
  const outputDirectory = process.argv[3] || __dirname;
  const profiles = JSON.parse(fs.readFileSync(profilesPath, "utf8"));
  const capture = buildCapture(profiles);
  const metrics = verifyCapture(profiles, capture);
  const files = captureFiles(capture);
  const rows = [];
  for (const [name, content] of Object.entries(files)) {
    const destination = path.join(outputDirectory, name);
    fs.mkdirSync(path.dirname(destination), { recursive: true });
    fs.writeFileSync(destination, content);
    rows.push({
      path: name,
      bytes: Buffer.byteLength(content),
      sha256: crypto.createHash("sha256").update(content).digest("hex")
    });
  }
  const manifest = {
    endpoint: capture.endpoint,
    cutoff: capture.cutoff,
    values: capture.values,
    primes: capture.primes,
    metrics,
    files: rows,
    verification: "exact integer arithmetic; native Lean verification pending"
  };
  fs.writeFileSync(path.join(outputDirectory, "residue-capture-witnesses.json"),
    JSON.stringify(manifest, null, 2) + "\n");
  console.log(JSON.stringify(metrics, null, 2));
}
