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
