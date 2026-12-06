/** Produce and check exact integer covering certificates on two adjacent half intervals. */
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {mkdirSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {dualCertificate, geometricRows} from "../forest/compress_duals.mjs";
import {physicalWords} from "../census/physical_words.mjs";

function certify(rows, half, word, population) {
  const selected = new Set();
  const rejected = new Set();
  for (let i = 0; i < half; i++) {
    const set = Math.floor(word / 2 ** i) % 2 ? selected : rejected;
    set.add(i);
  }
  assert.equal(selected.size, population);

  function prove(yes, no) {
    const hint = {};
    let leaf;
    try {
      leaf = dualCertificate(rows, yes, no, population, half, hint);
    } catch (error) {
      if (!["simplex pivot limit", "unexpected unbounded relaxation"].includes(error.message)) throw error;
    }
    if (leaf) {
      const denominator = leaf[1];
      const weights = leaf[0] === "l" ? leaf[2].map(index => [index, 1]) : leaf[2];
      const coefficients = Array(2 * half).fill(0);
      let cost = 0;
      for (const [index, weight] of weights) {
        assert(Number.isSafeInteger(weight) && weight > 0);
        const row = rows[index];
        cost += row.capacity * weight;
        for (const site of row.points) coefficients[site] += weight;
      }
      let deficit = 0;
      let bonus = 0;
      for (let site = 0; site < coefficients.length; site++) {
        if (!no.has(site)) deficit += Math.max(0, denominator - coefficients[site]);
        if (yes.has(site)) bonus += Math.max(0, coefficients[site] - denominator);
      }
      assert(Number.isSafeInteger(cost + deficit + bonus + 41 * denominator));
      assert(cost + deficit < 41 * denominator + bonus);
      return [denominator, weights];
    }
    let point = hint.point;
    if (point === undefined) {
      for (let i = half; i < 2 * half; i++) {
        if (!yes.has(i) && !no.has(i)) { point = i; break; }
      }
    }
    assert(point !== undefined, "no separating free site for " + word);
    return ["s", point, prove(new Set([...yes, point]), no), prove(yes, new Set([...no, point]))];
  }
  return prove(selected, rejected);
}

const [destination, populationText] = process.argv.slice(2);
const population = Number(populationText);
assert(destination && [21, 22].includes(population));
mkdirSync(destination, {recursive: true});
const rows = geometricRows(undefined, 41);
const words = [];
physicalWords(population, w => { if (w < 2 ** 41) words.push(w); });
assert.equal(words.length, population === 21 ? 19086 : 107);
const manifest = [];
for (let first = 0; first < words.length; first += 256) {
  const stop = Math.min(first + 256, words.length);
  const parts = [];
  let leaves = 0;
  let splits = 0;
  function count(tree) {
    if (tree[0] === "s") { splits++; count(tree[2]); count(tree[3]); }
    else leaves++;
  }
  for (const word of words.slice(first, stop)) {
    const tree = certify(rows, 41, word, population);
    count(tree);
    parts.push(JSON.stringify([word, tree]));
  }
  const data = parts.join("\n") + "\n";
  const part = first / 256;
  const file = population + "-" + String(part).padStart(3, "0") + ".jsonl";
  writeFileSync(join(destination, file), data);
  manifest.push({part, population, first, stop, first_word: words[first], last_word: words[stop-1],
    leaves, splits, bytes: Buffer.byteLength(data), sha256: createHash("sha256").update(data).digest("hex")});
}
writeFileSync(join(destination, population + "-manifest.json"), JSON.stringify(manifest, null, 2) + "\n");
