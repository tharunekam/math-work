import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const balanced=process.argv.includes("--balanced");
const cert=file(balanced?"stripe-720-redei-balanced-43.json":"stripe-720-redei-41.json");
const old=file("stripe-720-full-progression-obstruction.json");
const prefix=JSON.parse(readFileSync(process.argv[2],"utf8"));
assert.equal(rosterDigest([...prefix].sort((a,b)=>a[0]-b[0])),file("stripe-720-full-fresh2520.json").ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,old.stage_count).flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),old.ordinary_extension_sha256);
const held=new Set(prefix.concat(file("stripe-720-cross-cell-134.json").rows,extension).map(r=>r[0]));
for(const r of outside.concat(conditional,fresh,coupledRows))held.add(r[1]);
assert.equal(held.size,old.all);



const previous=new Set(held);
const incomplete=JSON.parse(readFileSync(process.argv[3],"utf8"));
for(const row of incomplete.rows)held.add(row[0]);
assert.equal(held.size,previous.size+91);
const all=JSON.parse(readFileSync(process.argv[4],"utf8")), freshRows=all.filter(r=>!held.has(r[0]));
const larger=[5276701,6715801].map(p=>[p,previous.has(p),held.has(p)]);
assert(larger.every(r=>!r[1]&&!r[2]));
writeFileSync(process.argv[5],JSON.stringify({old:previous.size,with91:held.size,larger,small:freshRows},null,2));
console.log(previous.size,held.size,larger,'available',freshRows.length);
