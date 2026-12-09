"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function verifySmallPrimeSources(valuesText, profilesText, sources, sha256, profileSource) {
  const values = JSON.parse(valuesText).values.map(BigInt);
  const options = JSON.parse(profilesText).options;
  const profileIndex = new Map(options.map((option, index) =>
    [option.label + ":" + option.m, index]));
  const maskBody = profileSource.split("private def profileMasks : Array (Finset Nat) := #[\n")[1]?.split("\n]")[0];
  const labelBody = profileSource.split("private def profileLabels : Array Int := #[\n")[1]?.split("\n]")[0];
  if (!maskBody || !labelBody) throw Error("Missing original profile declarations");
  const sourceMasks = [...maskBody.matchAll(/\{([^}]*)\}/g)].map(match =>
    match[1].split(",").filter(value => value.trim()).map(Number)
      .reduce((mask, index) => mask | (1n << BigInt(index)), 0n).toString(16));
  const sourceLabels = labelBody.split(",").map(Number);
  if (sourceMasks.length !== options.length || sourceLabels.length !== options.length ||
      options.some((option, index) =>
        option.m !== sourceMasks[index] || option.label !== sourceLabels[index])) {
    throw Error("Original Lean and JSON profile identities differ");
  }
  const prime = Array(3000).fill(true);
  prime[0] = prime[1] = false;
  for (let p = 2; p * p < 3000; p++) {
    if (prime[p]) {
      for (let multiple = p * p; multiple < 3000; multiple += p) {
        prime[multiple] = false;
      }
    }
  }
  const primes = prime.flatMap((yes, p) => yes && p > 3 ? [p] : []);
  const actual = new Map();
  let audits = 0;
  const sourceHashes = {};
  for (const [name, source] of Object.entries(sources)) {
    if (/\b(sorry|admit|axiom|native_decide)\b/.test(source)) {
      throw Error("Forbidden proof token in " + name);
    }
    sourceHashes[name] = sha256(source);
    audits += (source.match(/#print axioms/g) || []).length;
    for (const match of source.matchAll(/private def codes(\d+) : Array Nat := #\[\n([\s\S]*?)\n\]/g)) {
      const p = Number(match[1]);
      if (actual.has(p)) throw Error("Repeated prime source " + p);
      const codes = match[2].split(",").map(Number);
      const residueMatch = source.match(new RegExp("def residues" + p +
        " : Finset Nat := \\{([^}]*)\\}"));
      if (!residueMatch) throw Error("Missing active residues for " + p);
      const residues = residueMatch[1].split(",").map(Number);
      actual.set(p, { codes, residues });
    }
  }
  let parts = 0;
  let covered = 0;
  let large = 0;
  let free = 0;
  let empty = 0;
  let slots = 0;
  for (const p of primes) {
    const classes = Array.from({ length: p }, () => []);
    values.forEach((value, index) => classes[Number(value % BigInt(p))].push(index));
    const codes = classes.map(indices => {
      if (indices.length === 0) {
        empty++;
        return 0;
      }
      if (indices.length > 2) {
        const mask = indices.reduce((bits, index) => bits | (1n << BigInt(index)), 0n);
        const choice = profileIndex.get(p + ":" + mask.toString(16));
        if (choice === undefined || choice >= 4095) throw Error("Missing positive profile");
        large++;
        return choice + 1;
      }
      free++;
      return 4096 + indices[0] + 1 +
        (indices.length === 2 ? 256 * (indices[1] + 1) : 0);
    });
    const residues = classes.flatMap((indices, residue) => indices.length ? [residue] : []);
    const observed = actual.get(p);
    if (!observed || JSON.stringify(observed.codes) !== JSON.stringify(codes) ||
        JSON.stringify(observed.residues) !== JSON.stringify(residues)) {
      throw Error("Prime source mismatch " + p);
    }
    for (const residue of residues) {
      const code = codes[residue];
      let decoded;
      if (code < 4096) {
        const mask = BigInt("0x" + options[code - 1].m);
        decoded = values.flatMap((_, index) =>
          (mask & (1n << BigInt(index))) !== 0n ? [index] : []);
      } else {
        const packed = code - 4096;
        decoded = [packed % 256 - 1];
        if (Math.floor(packed / 256) > 0) decoded.push(Math.floor(packed / 256) - 1);
      }
      if (JSON.stringify(decoded) !== JSON.stringify(classes[residue])) {
        throw Error("Decoded partition mismatch");
      }
    }
    parts += residues.length;
    covered += values.length;
    slots += codes.length;
  }
  if (actual.size !== 428 || primes.length !== 428 || large !== 3739 || audits !== 887) {
    throw Error("Incomplete small-prime source family");
  }
  return {
    primes: primes.length,
    range: [primes[0], primes[primes.length - 1]],
    residue_parts: parts,
    index_residue_checks: covered,
    large_original_profiles: large,
    free_parts: free,
    empty_slots: empty,
    encoded_slots: slots,
    prime_three_reused_profiles: 3,
    total_original_positive_profiles: large + 3,
    source_files: Object.keys(sources).length,
    axioms_audits_pending: audits,
    source_sha256: sourceHashes,
    original_profile_source_sha256: sha256(profileSource),
    native_status: "pending"
  };
}

const directory = process.argv[2] || __dirname;
const sources = {};
for (const name of fs.readdirSync(directory)) {
  if (/^TenFactorSmallPrimeCapture\d{3}\.lean$/.test(name) ||
      ["FiniteResiduePartitions.lean", "TenFactorSmallPrimeEncoding.lean",
       "TenFactorSmallPrimes.lean"].includes(name)) {
    sources[name] = fs.readFileSync(path.join(directory, name), "utf8");
  }
}
const valuesText = fs.readFileSync(path.join(directory, "residue-capture-witnesses.json"), "utf8");
const profilesText = fs.readFileSync(path.join(directory, "ten-factor-profiles.json"), "utf8");
const profileSource = fs.readFileSync(path.join(directory, "TenFactorDataDefinitions.lean"), "utf8");
const sha256 = text => crypto.createHash("sha256").update(text, "utf8").digest("hex");
console.log(JSON.stringify(verifySmallPrimeSources(valuesText, profilesText, sources, sha256, profileSource), null, 2));
