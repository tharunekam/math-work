const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

const src = __dirname;
const catalogueText = fs.readFileSync(path.join(src, "EightCatalogue.lean"), "utf8");
const models = JSON.parse(catalogueText.match(/:= #(\[[\s\S]*?\n\])/)[1]);
const indices = Array.from({length: 8}, (_, i) => i);
const sites = Array.from({length: 13}, (_, i) => i);
const weight = Array.from({length: 256}, (_, mask) =>
  16 ** indices.reduce((count, i) => count + ((mask >> i) & 1), 0));
const bits = new Map();
const packOrder = (index, order) =>
  index + order.reduce((code, row, i) => code + row * 2 ** (8 + 3 * i), 0);
function unpackOrder(tag) {
  return indices.map(i => Math.floor(tag / 2 ** (8 + 3 * i)) % 8);
}
function columns(model, order) {
  return sites.map(p => order.reduce((mask, r, i) =>
    mask + (((model[r] >> p) & 1) << i), 0));
}
function sortedHex(cols) {
  return cols.slice().sort((a,b) => a-b).map(x => x.toString(16).padStart(2, "0")).join("");
}
function featureOrder(cols) {
  const scores = indices.map(i => cols.reduce((total, mask) =>
    total + (((mask >> i) & 1) ? weight[mask] : 0), 0));
  return indices.slice().sort((i,j) => scores[i] - scores[j] || i-j);
}
function relabel(cols, order) {
  return cols.map(mask => order.reduce((value, row, i) =>
    value + (((mask >> row) & 1) << i), 0));
}
const tags = [];
for (let part = 0; part < 16; part++) {
  const file = "EightWitness" + String(part).padStart(2,"0") + ".lean";
  const text = fs.readFileSync(path.join(src,"witnesses",file),"utf8");
  const pattern = /private def b\d+ : Bundle := ⟨\[[^\]]*\],\[[^\]]*\],\[([\s\S]*?)\]\s*⟩/g;
  for (const [, list] of text.matchAll(pattern)) {
    tags.push(...list.split(",").map(x => x.trim()).filter(Boolean).map(Number));
  }
}
assert.equal(tags.length,142075);
for (const tag of tags) {
  const index = tag % 256;
  const order = unpackOrder(tag);
  const form = columns(models[index], order);
  const sortedIndices = featureOrder(form);
  const key = sortedHex(relabel(form,sortedIndices));
  if (!bits.has(key)) bits.set(key,packOrder(index,sortedIndices.map(i => order[i])));
}
assert.equal(bits.size,1475);
for (const tag of tags) {
  const index = tag % 256;
  const form = columns(models[index],unpackOrder(tag));
  const order = featureOrder(form);
  const entry = bits.get(sortedHex(relabel(form,order)));
  assert.equal(entry % 256,index);
  const sortedRows = unpackOrder(entry);
  const restored = indices.map(i => sortedRows[order.indexOf(i)]);
  assert.equal(new Set(restored).size,8);
  assert.equal(sortedHex(columns(models[index],restored)),sortedHex(form));
}
const dictionary = Array.from(bits).sort(([left],[right]) => left < right ? -1 : left > right ? 1 : 0);
const entries = dictionary.map(([key,tag]) => "  (0x"+key+",0x"+tag.toString(16)+")");
const lean = "import EightBundle\n\nnamespace Erdos19.EightSearch.Compact\n\n"+
  "/-- Normalized incidence columns and the catalogue row orders that realize them. -/\n"+
  "def entries : Array (Nat × Nat) := #[\n"+entries.join(",\n")+"\n]\n\nend Erdos19.EightSearch.Compact\n";
if (process.argv.includes("--write")) fs.writeFileSync(path.join(src,"EightCompactDictionary.lean"),lean);
else assert.equal(fs.readFileSync(path.join(src,"EightCompactDictionary.lean"),"utf8"),lean);
console.log(JSON.stringify({original_forms:tags.length,models:models.length,normalized_forms:bits.size,
  dictionary_bytes:Buffer.byteLength(lean),reconstructed:tags.length}));
