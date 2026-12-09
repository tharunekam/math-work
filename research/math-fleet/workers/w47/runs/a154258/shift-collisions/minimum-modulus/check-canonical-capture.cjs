"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function verifyCanonicalSourceCapture(profilesText, sampleSource, profileSource, sources, sha256) {
  const profiles = JSON.parse(profilesText);
  const sampleBody = sampleSource.split("private def valueTable : Array Nat := #[\n")[1]?.split("\n]")[0]
    ?? sampleSource.split("def valueTable : Array Nat := #[\n")[1]?.split("\n]")[0];
  if (!sampleBody) throw Error("sample source declaration");
  const values = sampleBody.split(",").map(value => BigInt(value.trim()));
  const maskBody = profileSource.split("private def profileMasks : Array (Finset Nat) := #[\n")[1]?.split("\n]")[0];
  const labelBody = profileSource.split("private def profileLabels : Array Int := #[\n")[1]?.split("\n]")[0];
  if (!maskBody || !labelBody) throw Error("profile source declarations");
  const masks = [...maskBody.matchAll(/\{([^}]*)\}/g)].map(match =>
    match[1].split(",").filter(value => value.trim()).map(Number)
      .reduce((mask, index) => mask | 1n << BigInt(index), 0n).toString(16));
  const labels = labelBody.split(",").map(Number);
  if (masks.length !== 5148 || labels.length !== 5148 ||
      profiles.options.some((option, index) => option.m !== masks[index] || option.label !== labels[index])) {
    throw Error("profile identity");
  }
  const fibonacci = [0n, 1n];
  for (let index = 2; index <= 2 * profiles.endpoint; index++) {
    fibonacci.push(fibonacci[index - 1] + fibonacci[index - 2]);
  }
  const generated = [9n, 14n, 17n, 22n, 30n, 59n];
  for (let index = 6; index <= profiles.endpoint; index++) {
    generated.push(fibonacci[index] ** 2n + fibonacci[2 * index - 1]);
    if (index % 3 === 1) generated.push(fibonacci[index] ** 2n + fibonacci[2 * index - 3]);
  }
  if (values.length !== 255 || new Set(values).size !== 255 ||
      values.some((value, index) => value !== generated[index])) throw Error("sample values");
  const gcd = (first, second) => {
    while (second !== 0n) [first, second] = [second, first % second];
    return first;
  };
  const actualRows = new Map();
  const sourceHashes = {};
  let audits = 0;
  for (const [name, source] of Object.entries(sources)) {
    if (/\b(sorry|admit|axiom|native_decide)\b/.test(source)) throw Error("forbidden token " + name);
    sourceHashes[name] = sha256(source);
    audits += (source.match(/^#print axioms /gm) || []).length;
    const named = name.match(/^TenFactorCanonicalAnchor(\d{3})\.lean$/);
    if (!named) continue;
    const anchor = Number(named[1]);
    const residualBody = source.split("private def residualTable : Array Nat := #[\n")[1]?.split("\n]")[0];
    const factorBody = source.split("private def factorTable : Array (List Nat) := #[\n")[1]?.split("\n]")[0];
    const generatorsBody = source.match(/def generators : Finset Nat :=\s*\(\[([\s\S]*?)\] : List Nat\)/)?.[1];
    const closureBody = source.match(/def closure : Finset Nat :=\s*\(\[([\s\S]*?)\] : List Nat\)/)?.[1];
    if (!residualBody || !factorBody || generatorsBody === undefined || !closureBody) throw Error("table " + anchor);
    const parseNats = text => text.split(",").filter(value => value.trim()).map(value => BigInt(value.trim()));
    const residuals = parseNats(residualBody);
    const factors = JSON.parse("[" + factorBody + "]");
    const generators = parseNats(generatorsBody);
    const closure = parseNats(closureBody);
    const choices = new Map([...source.matchAll(/if divisor = (\d+) then (\d+) else/g)]
      .map(match => [BigInt(match[1]), Number(match[2])]));
    if (residuals.length !== 255 || factors.length !== 255 || actualRows.has(anchor)) throw Error("row width");
    actualRows.set(anchor, { residuals, factors, generators, closure, choices });
  }
  let factorizations = 0, factorEntries = 0, generatorMemberships = 0;
  let closedPairs = 0, closureValues = 0, canonicalProfiles = 0, earlyRejections = 0;
  const captured = new Set();
  const rows = [];
  for (let anchor = 0; anchor < 255; anchor++) {
    const row = actualRows.get(anchor);
    if (!row) throw Error("missing anchor " + anchor);
    for (let index = 0; index < 255; index++) {
      const residual = row.residuals[index], factors = row.factors[index];
      if (factors.some(factor => !Number.isSafeInteger(factor) || factor <= 0 || factor >= 3000)) throw Error("factor bound");
      const product = factors.reduce((product, factor) => product * BigInt(factor), 1n);
      const delta = values[index] < values[anchor] ? values[anchor] - values[index] : values[index] - values[anchor];
      if (product * residual !== delta || (residual === 0n) !== (index === anchor)) throw Error("factor witness");
      factorizations++; factorEntries += factors.length;
    }
    const generators = new Set(row.generators), closure = new Set(row.closure);
    if (generators.size !== row.generators.length || closure.size !== row.closure.length ||
        !closure.has(0n) || !closure.has(1n)) throw Error("finite table");
    const expectedGenerators = new Set(row.residuals.slice(anchor + 1));
    if (expectedGenerators.size !== generators.size ||
        [...expectedGenerators].some(value => !generators.has(value))) throw Error("suffix generation");
    generatorMemberships += 254 - anchor;
    for (const value of generators) {
      for (const divisor of closure) {
        if (!closure.has(gcd(value, divisor))) throw Error("closed pair");
        closedPairs++;
      }
    }
    let local = 0;
    for (const divisor of closure) {
      if (divisor <= 1n) continue;
      if (row.residuals.slice(0, anchor).some(value => value % divisor === 0n)) {
        earlyRejections++; continue;
      }
      const members = row.residuals.flatMap((value, index) => value % divisor === 0n ? [index] : []);
      if (members.length <= 2) continue;
      const mask = members.reduce((bits, index) => bits | 1n << BigInt(index), 0n).toString(16);
      const choice = row.choices.get(divisor);
      if (choice === undefined || choice < 0 || choice >= 5148 ||
          labels[choice] >= 0 || masks[choice] !== mask ||
          profiles.options[choice].n !== members.length) throw Error("canonical mask");
      if (captured.has(choice)) throw Error("repeated canonical profile");
      captured.add(choice); canonicalProfiles++; local++;
    }
    if (row.choices.size !== local) throw Error("unused profile witness");
    closureValues += row.closure.length;
    rows.push({ anchor, generators: generators.size, closure: closure.size, profiles: local });
  }
  if (actualRows.size !== 255 || canonicalProfiles !== 1406 ||
      captured.size !== labels.filter(label => label < 0).length) throw Error("complete capture");
  return {
    sample_values: values.length, anchors: actualRows.size, cutoff: 3000,
    factorization_equalities: factorizations, small_factor_entries: factorEntries,
    suffix_generator_memberships: generatorMemberships, closure_values: closureValues,
    closure_gcd_pairs: closedPairs, canonical_profiles: canonicalProfiles,
    earlier_anchor_rejections: earlyRejections, source_files: Object.keys(sources).length,
    axioms_audits_pending: audits, rows, source_sha256: sourceHashes,
    sample_source_sha256: sha256(sampleSource), profile_source_sha256: sha256(profileSource),
    native_status: "PENDING"
  };
}

const directory = process.argv[2] || __dirname;
const sources = {};
for (let anchor = 0; anchor < 255; anchor++) {
  const name = "TenFactorCanonicalAnchor" + String(anchor).padStart(3, "0") + ".lean";
  sources[name] = fs.readFileSync(path.join(directory, name), "utf8");
}
for (const name of ["CanonicalGcdCapture.lean", "TenFactorLargePrimes.lean", "TenFactorPrimeCovers.lean"]) {
  sources[name] = fs.readFileSync(path.join(directory, name), "utf8");
}
const sha256 = source => crypto.createHash("sha256").update(source).digest("hex");
const replay = verifyCanonicalSourceCapture(
  fs.readFileSync(path.join(directory, "ten-factor-profiles.json"), "utf8"),
  fs.readFileSync(path.join(directory, "TenFactorSampleValues.lean"), "utf8"),
  fs.readFileSync(path.join(directory, "TenFactorDataDefinitions.lean"), "utf8"),
  sources, sha256);
console.log(JSON.stringify(replay, null, 2));
