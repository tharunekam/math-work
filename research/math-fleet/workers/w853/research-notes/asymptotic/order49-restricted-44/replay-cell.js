"use strict";
const fs = require("node:fs");
const path = require("node:path");
const root = __dirname;
const native = path.resolve(root, "../order49-native-44");
const impl = path.resolve(root, "../order49-energy40/implementation");
const solver = require(path.join(impl, "solver.js"));
const read = (dir, name) => fs.readFileSync(path.join(dir, name), "utf8");
const json = (dir, name) => JSON.parse(read(dir, name));
const equal = (left, right) => JSON.stringify(left) === JSON.stringify(right);
const model = require(path.join(native, "stream.js")).factory(k => read(path.join(native, "engine"), k), 44);
const scalar = model.scalar();
if (!equal(scalar, json(root, "scalar.json"))) throw Error("original scalar mismatch");
const bank = json(native, "bank/baseline/initial.json");
for (let i = 0; i < 113; i += 8) bank.push(...json(native, "bank/part-" + i + "/planes-" + i + ".json"));
if (bank.length !== 124) throw Error("wrong number of support planes");

function replay(cell) {
  if (!Number.isInteger(cell) || cell < 0 || cell >= scalar.cuts.length) throw Error("unknown cell");
  const dir = path.join(root, "cells", String(cell));
  // Early small cells save the whole graph slice and its words together.
  const first = fs.existsSync(path.join(dir, "inventory.json")) ? null : json(dir, "0-words.json");
  if (first && (!first.exhausted || first.from !== 0 || first.cell !== cell || first.n !== 49 || first.L !== 44))
    throw Error("incomplete initial slice at cell " + cell);
  const inv = first ? {full:true, cell, knownWords:first.words.length, graph:first.graph} : json(dir, "inventory.json");
  if (!inv.full || inv.cell !== cell) throw Error("incomplete inventory at cell " + cell);
  const section = require("./graph-slice.js").slice(model, scalar, bank, cell, 0, inv.knownWords + 1);
  if (!section.exhausted || !equal(section.graph, inv.graph) || section.words.length !== inv.knownWords)
    throw Error("original graph differs at cell " + cell);
  if (first && !equal(first.words, section.words)) throw Error("initial words differ");
  if (first && first.words.length === 0) {
    const receipt = json(dir, "0-receipt.json");
    if (receipt.original !== 0 || receipt.verified !== 0 || receipt.remaining.length !== 0)
      throw Error("nonempty receipt for empty graph");
  }
  let verified = 0;
  for (let offset = 0; offset < section.words.length; offset += 1000) {
    const words = first ? first.words : json(dir, "words-" + offset + ".json");
    if (!equal(words, section.words.slice(offset, offset + 1000))) throw Error("word mismatch");
    const expected = json(dir, first ? "0-receipt.json" : "checked-" + offset + ".json");
    const result = solver.solveWords(k => read(impl, k), 44, words, expected);
    if (result.remaining.length || result.verified !== words.length) throw Error("unsettled word");
    verified += result.verified;
  }
  if (verified !== inv.knownWords) throw Error("incomplete terminal coverage");
  return {n:49, L:44, cell, verified};
}
const arg = process.argv[2];
if (arg === undefined) throw Error("provide a cell index or all");
const cells = arg === "all" ? scalar.cuts.map((_, i) => i) : [Number(arg)];
console.log(JSON.stringify(cells.map(replay)));
