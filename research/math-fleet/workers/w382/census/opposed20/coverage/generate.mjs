import {buildCentralFormula,verifyCentral} from "../capacity/crossing_window.mjs";
import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";

import {renderCoverage} from "./render.mjs";

const [directory]=process.argv.slice(2);
if(!directory)throw Error("Supply the generated source directory");
const stock=JSON.parse(readFileSync(new URL("../../../checker/forward-capacities-45.json",import.meta.url),"utf8"));
const cnf=buildCentralFormula(45,21,20,stock.capacities);
verifyCentral(cnf);
const sha256=text=>createHash("sha256").update(text).digest("hex");
assert.equal(sha256(cnf.dimacs),"80a9c0daecc9284241dbf8a0d21e0f21c133a86e76ff0a554cd5addbba96e58b");
const output=renderCoverage(cnf);
const files=Object.fromEntries(Object.entries(output.files).map(([name,source])=>[
  name,{sha256:sha256(source),bytes:Buffer.byteLength(source)}]));
const manifest={files,pages:output.pages.length,rows:output.rows,tags:output.tags,
  source_bytes:Object.values(files).reduce((a,x)=>a+x.bytes,0),
  largest_source:Math.max(...Object.values(files).map(x=>x.bytes))};
assert.deepEqual(manifest,JSON.parse(readFileSync(new URL("./sources.json",import.meta.url),"utf8")));
mkdirSync(directory,{recursive:true});
for(const [name,source] of Object.entries(output.files))writeFileSync(join(directory,name+".lean"),source);
console.log(JSON.stringify({...manifest,files:Object.keys(files).length,formula_sha256:sha256(cnf.dimacs)}));
