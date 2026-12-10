#!/usr/bin/env node
// Run from a checkout containing the exact two pinned sources:
// node suffix-arithmetic-audit.mjs [certificate.lean] [suffix.lean]
// This checks the numerical formulas independently. It does not invoke Lean.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const sourceGitBlob = "abebcf23c614429cefad1044175507174d81f5c5";
const certificateGitBlob = "31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f";
function pinnedSource(path, expected) {
  const bytes = readFileSync(path);
  const digest = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
  if (digest !== expected) throw Error("Unexpected source blob for " + path + ", got " + digest);
  return bytes.toString("utf8");
}

function auditSuffix(cert, sourceGitBlob, certificateGitBlob) {
  const stepsLiteral = cert.match(/def steps : List Step := \[([\s\S]*?)\]\n/);
  const periodLiteral = cert.match(/def period : Nat := (\d+)/);
  if (!stepsLiteral || !periodLiteral) throw Error("Cannot locate the exact steps or period");
  const full = [...stepsLiteral[1].matchAll(/\((\d+),\s*(\d+),\s*(\d+)\)/g)].map(m => BigInt(m[1]));
  if (full.length !== 231 || full.some(q => q <= 1n)) throw Error("Unexpected original radix list");
  const base = 2027025n;
  const declared = BigInt(periodLiteral[1]);
  const period = qs => qs.reduce((p, q) => p * q, base);
  const interpret = h => {
    const selected = full.slice(Math.max(0, full.length + 1 - h.length));
    if (selected.length + 1 !== h.length) throw Error("Invalid history shape");
    let decoded = h[h.length - 1];
    let N = base;
    for (let j = selected.length - 1; j >= 0; j--) {
      decoded += h[j] * N;
      N *= selected[j];
    }
    return decoded;
  };
  const starts = [0n, 1n, base / 2n, base - 1n];
  let identities = 0, bounds = 0, depthChecks = 0, endpointChecks = 0;
  for (let si = 0; si < starts.length; si++) {
    let h = [starts[si]];
    let N = base;
    if (interpret(h) !== starts[si]) throw Error("Seed mismatch");
    for (let i = full.length - 1; i >= 0; i--) {
      const q = full[i], old = interpret(h), tail = full.slice(i + 1);
      if (period(tail) !== N || old >= N || h.length !== tail.length + 1) {
        throw Error("Incorrect suffix at original step " + i);
      }
      depthChecks++;
      for (const t of [0n, 1n, q - 1n, q, 2n * q + 1n]) {
        const next = interpret([t, ...h]);
        if (next !== old + t * N) throw Error("Digit identity at original step " + i);
        identities++;
        if (t < q) {
          if (next >= q * N) throw Error("Bound at original step " + i);
          bounds++;
        }
      }
      const selected = si === 0 ? 0n : si === 1 ? 1n : si === 2 ? BigInt(i + 1) % q : q - 1n;
      h = [selected, ...h];
      N *= q;
    }
    if (N !== declared || h.length !== 232 || interpret(h) >= N) throw Error("Final history");
    if (si === 0 && interpret(h) !== 0n) throw Error("Zero endpoint");
    if (si === 3 && interpret(h) !== declared - 1n) throw Error("Maximal endpoint");
    if (si === 0 || si === 3) endpointChecks++;
  }
  return {
    schema:"finite-suffix-arithmetic-audit/v1",
    session:"sess-20261210-0100-a62e",
    sourceGitBlob,
    certificateGitBlob,
    radices:full.length,
    historyLength:full.length + 1,
    seedCases:starts.map(String),
    suffixDepthChecks:depthChecks,
    oneDigitIdentityChecks:identities,
    legalChildBounds:bounds,
    fullPeriodConfirmed:period(full) === declared,
    fullPeriodDigits:declared.toString().length,
    fullEndpointChecks:endpointChecks,
    method:"Independent BigInt recurrence with the exact original 231 radix labels, four seed/history patterns, and five tested digits including two outside the legal range for the shape-only identity. Arithmetic evidence only, no Lean verification inferred.",
    inputs:{
      sourceModule:"SunDigitDecoderSuffixA62e",
      base:base.toString(),
      radices:"The first component of each ordered Step in the original certificate",
      digitPatterns:["all zero","all one","(zero-based original step index + 1) modulo q","all q − 1"],
      testedAtEachParent:["0","1","q−1","q","2q+1"]
    },
    observations:[
      "For a history with the seed at the end, choosing full.drop(full.length+1−history.length) selected exactly the restored suffix at every tested depth.",
      "Interpreting a newly prepended digit equaled the old interpreted value plus digit times the old suffix period for every tested digit.",
      "Every tested legal digit produced a value strictly below the enlarged period.",
      "The final all-zero and all-maximal histories had values zero and period−1."
    ],
    scope:"This is an independent arithmetic check of the specified formulas. No Lean compiler, kernel, or axiom result for the suffix file is claimed."
  };
}

const cert = pinnedSource(process.argv[2] ?? "lemmas/SunPeelingCertificateA639.lean", certificateGitBlob);
pinnedSource(process.argv[3] ?? "lemmas/SunDigitDecoderSuffixA62e.lean", sourceGitBlob);
process.stdout.write(JSON.stringify(auditSuffix(cert, sourceGitBlob, certificateGitBlob), null, 2) + "\n");
