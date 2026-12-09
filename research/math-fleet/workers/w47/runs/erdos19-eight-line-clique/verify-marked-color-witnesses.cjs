"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const {execFileSync} = require("node:child_process");

const regenerate = execFileSync(process.execPath,
  [path.join(__dirname,"make-marked-color-witnesses.cjs")],{maxBuffer:8*1024*1024,encoding:"utf8"});
const search = JSON.parse(regenerate);
const expected = search.groups.flatMap(group => group.entries.map(entry =>
  ({core:group.core,counts:entry.privateCounts,tags:entry.tags})));
const directory = path.join(__dirname,"witnesses");
const files = fs.readdirSync(directory).filter(f => /^EightWitness\d{2}\.lean$/.test(f)).sort();
const observed = [];
const array = text => text.trim().split(",").filter(Boolean).map(Number);
for (const file of files) {
  const source = fs.readFileSync(path.join(directory,file),"utf8");
  const declarations = /^private def b\d+ : Bundle := ⟨\[([\d,]+)\],\[([\d,]+)\],\[([\d,\s]+)\]⟩/gm;
  for (const match of source.matchAll(declarations))
    observed.push({core:array(match[1]),counts:array(match[2]),tags:array(match[3])});
}
if (expected.length!==907 || JSON.stringify(observed)!==JSON.stringify(expected))
  throw Error("the stored Lean witness rows differ from the independently generated orbit table");
let total=0;
const hash=crypto.createHash("sha256");
for (const entry of observed) {
  for (const tag of entry.tags) {
    const model=tag%256, orderCode=Math.floor(tag/256);
    const order=Array.from({length:8},(_,i)=>Math.floor(orderCode/8**i)%8);
    if(model>=239 || new Set(order).size!==8) throw Error("invalid original model or permutation");
    const bytes=Buffer.alloc(4);bytes.writeUInt32LE(tag);hash.update(bytes);
    total++;
  }
}
if(total!==142075 || total!==search.count || files.length!==16) throw Error("incomplete rank-eight corpus");
console.log(JSON.stringify({lean_modules:files.length,viable_bases:observed.length,explicit_isomorphisms:total,
  labels_per_isomorphism:8,tag_encoding:"uint32 little-endian in finite-search order",
  tag_stream_sha256:hash.digest("hex")},null,2));
