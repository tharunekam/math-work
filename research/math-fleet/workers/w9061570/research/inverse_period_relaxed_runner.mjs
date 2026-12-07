import { readFileSync, writeFileSync, renameSync, existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";
import engine from "./inverse_period_relaxed.mjs";
import lucas from "./inverse_period_lucas.mjs";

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
for (const prime of Object.keys(factors)) lucas.verify(BigInt(prime));

const hash = value => createHash("sha256").update(value).digest("hex");
const identity = {
  engine_sha256: hash(readFileSync(join(directory, "inverse_period_relaxed.mjs"))),
  factorization_sha256: hash(factorizationBytes),
  certificate_sha256: hash(certificateBytes)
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
