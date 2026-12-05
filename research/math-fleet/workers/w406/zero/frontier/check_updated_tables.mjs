import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";
import {createRequire} from "node:module";
const require = createRequire(import.meta.url);
const {loadEvidence, replayZeroRoot} = require("./replay_frontier.cjs");
const {arithmetic} = require("../direct/verify_847.cjs");
const [repository, proof] = process.argv.slice(2);
if (!repository || !proof) throw Error("usage: node check_updated_tables.mjs REPO COMPLETE_LEAN_PROOF");
const source = fs.readFileSync(path.resolve(proof));
const digest = createHash("sha256").update(source).digest("hex");
if (digest !== "efdba341393fcf89c3316f2f89bf80a1754363bf7095e4552da54d69edb5935e") throw Error("unexpected compact certificate input");
const arithmeticChecker = arithmetic(source.toString("utf8"));
const {rows, reader} = loadEvidence(repository);
const counts = {roots:0, nodes:0, terminal:0, priced:0};
for (const record of rows) {
  const result = replayZeroRoot(record, reader, arithmeticChecker);
  counts.roots++;
  for (const field of Object.keys(result)) counts[field] += result[field];
}
if (counts.roots !== 4958 || counts.nodes !== 365544 || counts.terminal !== 90443 || counts.priced !== 275101)
  throw Error("incomplete zero forest");
const metrics = arithmeticChecker.metrics;
if (metrics.price_inequalities !== 17602755 || metrics.congruences !== 4450526 ||
    metrics.unique_composite_queries !== 218709 || metrics.slow_tests !== 13849)
  throw Error("arithmetic replay differs from the independent receipt");
console.log(JSON.stringify({counts, metrics, sha256:digest}, null, 2));
