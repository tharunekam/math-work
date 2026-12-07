"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function primesThrough(limit) {
  const composite = new Uint8Array(limit + 1);
  for (let p = 2; p * p <= limit; p++) {
    if (composite[p]) continue;
    for (let n = p * p; n <= limit; n += p) composite[n] = 1;
  }
  const primes = [];
  for (let n = 2; n <= limit; n++) if (!composite[n]) primes.push(n);
  return primes;
}

function replay(certificate, vector) {
  const primes = primesThrough(certificate.cutoff);
  const residues = vector.residues;
  const width = vector.gap;
  if (certificate.primes !== primes.length || vector.prime_count !== primes.length ||
      primes.at(-1) !== vector.last_prime || residues.length !== primes.length ||
      certificate.width !== width || certificate.covered !== width - 1) throw Error("metadata");
  const omitted = new Set(certificate.omitted_zero_based_prime_indices);
  if (omitted.size !== certificate.omitted_rows || [...omitted].some(i=>!Number.isInteger(i)||i<0||i>=primes.length))
    throw Error("omitted prime label");
  const multiplicity = new Uint16Array(width + 1);
  const retained = new Uint8Array(width + 1);
  for (let i = 0; i < primes.length; i++) {
    const p = primes[i], r = residues[i];
    if (!Number.isInteger(r) || r < 0 || r >= p) throw Error("residue");
    for (let n = r; n <= width; n += p) {
      multiplicity[n]++;
      if (!omitted.has(i)) retained[n] = 1;
    }
  }
  let incidences = 0, unique = 0, max = 0;
  const holes = [];
  for (let n = 0; n <= width; n++) {
    const count = multiplicity[n];
    incidences += count;
    if (count === 0) holes.push(n);
    if (count === 1) unique++;
    max = Math.max(count, max);
  }
  if (holes.length !== 2 || holes[0] !== 0 || holes[1] !== width ||
      incidences !== certificate.incidences || unique !== certificate.unique || max !== certificate.max)
    throw Error("coverage");
  const left = certificate.original_translation, right = left + certificate.original_span;
  if (left < 0 || right <= left || right > width) throw Error("retained span");
  for (let n = left + 1; n < right; n++) if (!retained[n]) throw Error("retained hole");
  return {cutoff: certificate.cutoff, primes: primes.length, width, covered: width-1,
          incidences, unique, max, holes, omitted: omitted.size, retainedCovered: right-left-1};
}

function main() {
  const directory = __dirname;
  const certificates = JSON.parse(fs.readFileSync(path.join(directory, "certificates.json"), "utf8"));
  return certificates.map(entry => {
    const data = fs.readFileSync(path.join(directory, entry.vector));
    const sha256 = crypto.createHash("sha256").update(data).digest("hex");
    if (sha256 !== entry.sha256) throw Error("vector SHA-256");
    return {...replay(entry, JSON.parse(data)), sha256};
  });
}

console.log(JSON.stringify(main(), null, 2));
