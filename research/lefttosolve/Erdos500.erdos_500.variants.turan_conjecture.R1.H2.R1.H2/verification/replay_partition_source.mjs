import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const source = readFileSync(fileURLToPath(new URL("../W390PartitionLink.lean", import.meta.url)), "utf8");
const four = readFileSync(fileURLToPath(new URL("../W390FourTrace.lean", import.meta.url)), "utf8");
const sha256 = text => createHash("sha256").update(text).digest("hex");
const blob = text => createHash("sha1").update("blob " + Buffer.byteLength(text) + "\0").update(text).digest("hex");
const key = vertices => vertices.join(" ");
const faces = q => [
  [q[0], q[1], q[2]],
  [q[0], q[1], q[3]],
  [q[0], q[2], q[3]],
  [q[1], q[2], q[3]]
].map(key);

const prefix = source.slice(0, source.indexOf("  by_cases hacx"));
const yes = source.slice(source.indexOf("  · have hacz"), source.indexOf("  · have hacxzero"));
const no = source.slice(source.indexOf("  · have hacxzero"));
const initial = new Map(
  [...prefix.matchAll(/have \w+ : \(e (\w+) (\w+) (\w+) : ℕ\) = ([01]) := bit_value/g)]
    .map(match => [key(match.slice(1, 4)), Number(match[4])])
);
assert.equal(initial.size, 21);

function assignments(quartetFaces, known, law) {
  const rows = [];
  for (let mask = 0; mask < 16; mask++) {
    const bits = quartetFaces.map((_, i) => mask >> i & 1);
    if (quartetFaces.some((face, i) => known.has(face) && known.get(face) !== bits[i])) continue;
    const sum = bits.reduce((a, b) => a + b, 0);
    if (sum !== (law === 1 ? 1 : 4)) rows.push(bits);
  }
  return rows;
}

function replay(block, known) {
  let count = 0;
  const pattern = /have (\w+) : \(e (\w+) (\w+) (\w+) : ℕ\) = ([01]) := by\n\s+have law := \(hc (\w+) (\w+) (\w+) (\w+)\)\.([12])/g;
  for (const match of block.matchAll(pattern)) {
    const target = key(match.slice(2, 5));
    const value = Number(match[5]);
    const quartetFaces = faces(match.slice(6, 10));
    const law = Number(match[10]);
    const possible = assignments(quartetFaces, known, law);
    const index = quartetFaces.indexOf(target);
    assert(index >= 0 && possible.length > 0, match[1]);
    assert(possible.every(bits => bits[index] === value), match[1]);
    known.set(target, value);
    count++;
  }
  return count;
}

const rootCount = replay(prefix, initial);
const positive = new Map(initial);
positive.set("a c x", 1);
const yesCount = replay(yes, positive);
const negative = new Map(initial);
negative.set("a c x", 0);
const noCount = replay(no, negative);
assert.deepEqual([rootCount, yesCount, noCount], [18, 5, 7]);

for (const [block, known] of [[yes, positive], [no, negative]]) {
  const match = /have contradiction := \(hc (\w+) (\w+) (\w+) (\w+)\)\.([12])/.exec(block);
  assert(match);
  assert.equal(assignments(faces(match.slice(1, 5)), known, Number(match[5])).length, 0);
}

console.log(JSON.stringify({
  source_blob: blob(source),
  source_sha256: sha256(source),
  source_bytes: Buffer.byteLength(source),
  actual_emitted_source_replayed: true,
  pivot_values: 21,
  root_inferences: rootCount,
  positive_branch_inferences: yesCount,
  negative_branch_inferences: noCount,
  terminal_conflicts: 2,
  assignments_per_inference: 16,
  lean_kernel: "pending",
  four_trace: {
    blob: blob(four),
    sha256: sha256(four),
    bytes: Buffer.byteLength(four),
    lean_kernel: "pending"
  }
}, null, 2));
