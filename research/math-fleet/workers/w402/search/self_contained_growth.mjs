/** Split the verified mathematical reductions from executable graph certificates.
 * The finite distance namespaces are retained byte for byte.  Every resulting
 * module is submitted to the original canonical linter and stock Lean checker.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join, dirname } from "node:path";

import { parseInputs, classify, assemble } from "./graph_declarations.mjs";

const [worker, destination] = process.argv.slice(2);
assert.ok(worker && destination, "expected worker and destination directories");
const manifest = JSON.parse(readFileSync(join(worker, "checker/growth-packet.json")));
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const sources = manifest.files.map(entry => {
 const raw = readFileSync(join(worker, entry.source));
 assert.equal(digest(raw), entry.sha256);
 assert.equal(raw.length, entry.bytes);
 return raw.toString("utf8");
});
// Replace the single original deletion theorem with its compiler-corrected text.
const repair = JSON.parse(readFileSync(join(worker, "checker/self-contained-packet.json"))).deletion_repair;
const theoremText = text => {
 const from = text.indexOf("theorem delete_certified_pattern");
 const to = text.indexOf("#print axioms", from);
 if (from < 0 || to <= from) throw Error("deletion theorem delimiters differ");
 return text.slice(from, to).trimEnd();
};
const fixed = readFileSync(join(worker, repair.file), "utf8");
assert.equal(digest(fixed), repair.current);
const begin = sources[0].indexOf("theorem delete_certified_pattern");
const end = sources[0].indexOf("\n\nend W402.EdgeMinimal", begin);
if (begin < 0 || end <= begin) throw Error("original deletion theorem is missing");
const originalTheorem = sources[0].slice(begin, end).trimEnd();
assert.equal(digest(originalTheorem), repair.prior_theorem_sha256);
assert.equal(sources[0].split(originalTheorem).length, 2);
sources[0] = sources[0].replace(originalTheorem, () => theoremText(fixed));
const parsed = parseInputs(sources);
const selection = classify(sources, parsed);
const modules = assemble(sources, parsed, selection);
for (const file of manifest.files) {
 const raw = Buffer.from(modules[file.index]);
 assert.ok(raw.length <= 512 * 1024);
 const path = join(destination, file.path);
 mkdirSync(dirname(path), { recursive: true });
 writeFileSync(path, raw);
}
console.log(JSON.stringify({
 shared_mathematical_theorems: [...selection.maths],
 files: manifest.files.map(entry => ({ path: entry.path, bytes: Buffer.byteLength(modules[entry.index]), sha256: digest(modules[entry.index]) }))
}, null, 2));
