import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";

const [dataPath, receiptPath] = process.argv.slice(2);
if (!dataPath || !receiptPath) {
  throw new Error("Pass the GraphMemoData.lean path and the output receipt path");
}
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
const functionBytes = readFileSync(new URL("./replay_guarded.function.js", import.meta.url));
const sourceBytes = readFileSync(dataPath);
if (hash(functionBytes) !== "38b5b886116b2b6d65d196fbb7b5f25322b867f8821f99777b50ed92240a1248") {
  throw new Error("The recorded independent replay source differs");
}
if (hash(sourceBytes) !== "b93216b69cd57b14ea46f011b806bb65f9032826583be55b3de6642f7dce46da") {
  throw new Error("The original packed data source differs");
}
const replay = eval("(" + functionBytes.toString("utf8") + ")");
const started = Date.now();
const result = await replay(sourceBytes.toString("utf8"), async progress => {
  if (progress.nodes % 20000 === 0) process.stderr.write(JSON.stringify(progress) + "\n");
});
const report = {
  ...result.report,
  started_at: new Date(started).toISOString(),
  finished_at: new Date().toISOString(),
  seconds: (Date.now() - started) / 1000,
  source_sha256: hash(functionBytes),
  data_sha256: hash(sourceBytes),
  pivot_sha256: hash(result.pivots),
  reference_sha256: hash(result.references),
  raw_tape_sha256: hash(result.tape),
  verification: "Independent reconstruction of the static canonical batches with sequential target pruning"
};
if (report.pivot_sha256 !== "657ff2e086611752fbb5294344890df6d41948d5c6bfd85b5e98f9b7fe739c12" ||
    report.reference_sha256 !== "c0144dcb01c23b39393435cb12ae03e190493e3553f9d754ba3558731c2aa24a" ||
    report.raw_tape_sha256 !== "40b6ee7cb3397112050cefe96fe0fa5a730b5d1e456dbb5f8a1d328ddd944b1b" ||
    report.finalOffset !== "186528929344327119") {
  throw new Error("The complete original certificate identity differs");
}
writeFileSync(receiptPath, JSON.stringify(report, null, 2) + "\n");
process.stdout.write(JSON.stringify(report, null, 2) + "\n");
