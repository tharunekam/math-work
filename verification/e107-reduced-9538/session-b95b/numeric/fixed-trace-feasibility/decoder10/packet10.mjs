// Run with Node from any directory, inside this checkout. No downloads or broad replay.
// The 1046-byte ASCII packet is printed exactly, without a trailing newline.
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";

const read = path => readFileSync(new URL(path, import.meta.url), "utf8");
const hash = text => createHash("sha256").update(text).digest("hex");
const json = read("../../fixed-case10/certificate.json");
assert.equal(hash(json), "9dec2bf0b2b64cc102e6f3bfec8fe48e4b2660e7fa161f9e129b67fdeacf6d45");
const cert = JSON.parse(json);
assert.equal(cert.case_index, 10);
assert.equal(cert.all_weaken_zero, true);
assert.equal(cert.steps.length, 8);
assert.equal(cert.steps.flat().length, 479);

// Independent implementation of analyze.mjs's little-endian packet. Retain
// leading zero groups by using the bit count instead of stopping at x = 0.
let x = 0n, count = 0n;
function put(value, width) {
  assert(Number.isSafeInteger(value) && value >= 0 && value < 2 ** width);
  x |= BigInt(value) << count;
  count += BigInt(width);
}
put(cert.steps.length, 11);
for (const parents of cert.steps) {
  assert(parents.length > 0);
  put(parents.length, 9);
  for (const id of parents) put(id, 14);
}
const digit = n => String.fromCharCode(35 + n + Number(n >= 57));
let packet = "";
for (let i = 0n; i < count; i += 13n) {
  const group = Number((x >> i) & 8191n);
  packet += digit(group % 91) + digit(Math.floor(group / 91));
}
assert.equal(packet.length, 1046);
assert.equal(hash(packet), "9022e9eedebf2005546db4a11d884857c0a94d178812bbe77ce0a2c053179880");
const leanPacket = "private def packet10 : List String := " + JSON.stringify(packet.match(/.{1,32}/g));
const explicit = read("../../fixed-case10/FixedCase10.lean");
assert.equal(hash(explicit), "44e4b52004e236a9dfbd843281f8b2b135776ae5adfe961e2221d0a639458621");
const trace = "private def fixedTrace : List Step := [\n" +
  cert.steps.map(ids => "  ⟨" + ids[0] + ",[" + ids.slice(1).join(",") + "],⟨0,0⟩⟩").join(",\n") + "\n]\n";
assert(explicit.includes(trace));
const eq = read("Base91Chunk10.lean"), replay = read("Base91ChunkReplay10.lean");
const block = source => source.slice(source.indexOf("namespace E107Base91"), source.indexOf("end E107Base91") + "end E107Base91\n".length);
assert.equal(block(eq), block(replay));
assert.equal(Buffer.byteLength(block(eq)), 1235);
assert(eq.includes(trace));
for (const src of [eq, replay]) assert(src.includes(leanPacket + "\n"));
assert(replay.includes("private def units : List Nat := " + JSON.stringify(cert.units) + "\n"));
const receipt = JSON.parse(read("receipt.json"));
for (const [name,src] of [["Base91Chunk10",eq],["Base91ChunkReplay10",replay]]) {
  const check = receipt.accepted_modules.find(m => m.module === name);
  assert.equal(hash(src),check.files[name + ".lean"].sha256);
}
process.stdout.write(packet);
