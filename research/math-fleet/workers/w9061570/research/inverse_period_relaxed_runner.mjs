import { readFileSync, writeFileSync, renameSync, existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";
import engine from "./inverse_period_relaxed.mjs";
import lucas from "./inverse_period_lucas.mjs";
import { ellipticPrimality, checkEllipticPrime } from "./inverse_period_elliptic.mjs";

const [periodText, output] = process.argv.slice(2);
const period = Number(periodText);
if (!Number.isInteger(period) || period < 1 || period > 100 || !output) {
  throw Error("Usage: node inverse_period_relaxed_runner.mjs PERIOD OUTPUT.json");
}
const directory = dirname(fileURLToPath(import.meta.url));
const factorsPath = join(directory, "published-repunit-factorizations.json");
const certificatesPath = join(directory, "inverse-period-lucas-supplement.json");
const factorizationBytes = readFileSync(factorsPath);
const certificateBytes = readFileSync(certificatesPath);
const factors = JSON.parse(factorizationBytes).factorizations[String(period)];
lucas.certificates = JSON.parse(certificateBytes);
lucas.verified = new Set(["2"]);
const curveBytes = readFileSync(join(directory, "inverse-period97-elliptic.json"));
const curve = JSON.parse(curveBytes);
for (const prime of Object.keys(factors)) {
  if (prime !== curve.certificate.n) {
    lucas.verify(BigInt(prime));
    continue;
  }
  const affine = ellipticPrimality.verify(curve.certificate, q => lucas.verify(q));
  if (JSON.stringify(affine) !== JSON.stringify(curve.verification)) throw Error("Affine certificate disagrees");
  checkEllipticPrime(prime, curve.certificate.q, curve.certificate.b,
    ...affine.Q, q => lucas.verify(q));
}

const hash = value => createHash("sha256").update(value).digest("hex");
const identity = {
  engine_sha256: hash(readFileSync(join(directory, "inverse_period_relaxed.mjs"))),
  factorization_sha256: hash(factorizationBytes),
  certificate_sha256: hash(certificateBytes),
  elliptic_verifier_sha256: hash(readFileSync(join(directory, "inverse_period_elliptic.mjs"))),
  elliptic_certificate_sha256: hash(curveBytes)
};
let state = null;
if (existsSync(output)) {
  const previous = JSON.parse(readFileSync(output, "utf8"));
  if (JSON.stringify(previous.identity) !== JSON.stringify(identity)) {
    throw Error("Checkpoint input hashes differ");
  }
  state = previous.result;
}
do {
  state = engine.search(period, factors, state, 10000);
  const receipt = { identity, certified_factorization: true, factorization: factors, result: state };
  writeFileSync(output + ".partial", JSON.stringify(receipt, null, 2) + "\n");
  renameSync(output + ".partial", output);
  console.log(JSON.stringify({period, outer: state.completed_outer, total: state.total_outer,
    complete: state.complete, denominators: state.exact_denominators,
    widths: state.width_candidates, relaxed_encodings: state.relaxed_encodings.length}));
} while (!state.complete);
