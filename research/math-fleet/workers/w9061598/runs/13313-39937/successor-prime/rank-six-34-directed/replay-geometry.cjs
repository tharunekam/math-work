"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {readRows}=require("../rank-six-prefix36-inputs/decode.cjs"),{statistics}=require("./extended-geometry.cjs");
const parts=fs.readdirSync(__dirname).filter(f=>/^range-\d+\.json$/.test(f)).sort().map(f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")));
assert.equal(parts[0].start,0);for(let i=1;i<parts.length;i++)assert.equal(parts[i-1].end,parts[i].start);assert.equal(parts.at(-1).end,5720);
const input=JSON.parse(fs.readFileSync(path.join(__dirname,"../rank-six-spare35-geometry.json"),"utf8"));
const geometry=statistics(readRows().filter(x=>x.length===34),parts,input.pool);
assert.deepEqual(geometry,JSON.parse(fs.readFileSync(path.join(__dirname,"extended-geometry.json"),"utf8")));
console.log(geometry.rows,"named continuations,",geometry.subsets,"exact subsets,",geometry.wordCollisions.length,"collisions, conditional valuation bound",geometry.maxCap);
