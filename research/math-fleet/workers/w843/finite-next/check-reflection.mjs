import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {resolve, join} from "node:path";
import {fileURLToPath} from "node:url";
import {reflectedProfile} from "./odd-reflection.mjs";

const [certificate, witness] = process.argv.slice(2);
if (!certificate || !witness) throw new Error("give the full stored certificate and lower witness");
const input = JSON.parse(readFileSync(certificate, "utf8"));
const rows = input.profiles.map(row => {
  const reflected = reflectedProfile(row, input.length);
  assert.deepEqual(reflectedProfile(reflected, input.length), row);
  return reflected;
}).sort((a, b) => 5 * (a.profile[1] - b.profile[1]) + a.profile[2] - b.profile[2]);
const directory = mkdtempSync(join(tmpdir(), "w843-reflection-"));
try {
  const path = join(directory, "reflected.json");
  const bytes = JSON.stringify({cutoff: input.cutoff, length: input.length, profiles: rows}) + "\n";
  writeFileSync(path, bytes);
  const replay = fileURLToPath(new URL("./replay-pair.mjs", import.meta.url));
  const run = filename => JSON.parse(execFileSync(process.execPath, [replay, filename, resolve(witness)], {encoding: "utf8"}));
  const original = run(resolve(certificate)), reflected = run(path);
  assert.deepEqual(original, reflected);
  console.log(JSON.stringify({cutoff: input.cutoff, length: input.length,
    profiles: rows.length, involutions: rows.length, whole_reflected_proof: reflected.proof,
    reflected_sha256: createHash("sha256").update(bytes).digest("hex")}, null, 2));
} finally {
  rmSync(directory, {recursive: true, force: true});
}
