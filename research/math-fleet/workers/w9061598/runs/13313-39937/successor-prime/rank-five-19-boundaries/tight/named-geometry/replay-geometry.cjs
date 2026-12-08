"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const {extended, seed} = require("../../../replay-rank-five-2p50.cjs");
const {geometry} = require("../../../rank-five-18-spare/geometry.cjs");
const studyRoot=path.resolve(__dirname,"../../..");
const read = p => JSON.parse(fs.readFileSync(path.join(studyRoot,p),"utf8"));
const hash = s => crypto.createHash("sha256").update(s).digest("hex");
const tight = "rank-five-19-boundaries/tight/";
const source = read(tight+"manifest.json");
const pool = [...read("rank-five-21-regular/complete.json").pool,
              ...read("rank-five-20-spare/extended-pool.json").newMarks];
assert.equal(new Set(pool).size,629);
const buckets = new Map();
for (const [name, digest, count] of source.files) {
  const bytes=fs.readFileSync(path.join(studyRoot,tight,name));assert.equal(hash(bytes),digest);
  const rows=JSON.parse(bytes);assert.equal(rows.length,count);
  for(const [si,ri,cut,upper,lower,names,forms] of rows) {
    if(!buckets.has(si))buckets.set(si,[]);
    buckets.get(si).push({ri,cut,names});
  }
}
let seen=0,total=0;
const all=[];
const outputs=path.join(__dirname,"results");fs.mkdirSync(outputs,{recursive:true});
const firstSeed=Number(process.argv[2]??0),lastSeed=Number(process.argv[3]??169);
for(const [si,patterns] of buckets){
  if(si<firstSeed||si>=lastSeed)continue;
  console.log("seed",si,patterns.length);
  const seedRows=extended.boundedExtension(seed.kept.slice(si,si+1),20,2**50-1).survivors.filter(row=>row.length===19);
  for(const {ri,cut,names} of patterns) {
    assert.ok(seedRows[ri]);
    for(const q of names) {
      assert.ok(BigInt(q)>BigInt(seedRows[ri][18])&&BigInt(q)<=BigInt(cut));
      all.push([...seedRows[ri].map(String),q]);seen++;
    }
    total++;
  }
}
if(firstSeed===0&&lastSeed===169){assert.equal(total,2508);assert.equal(seen,6264);}
fs.writeFileSync(path.join(outputs,`rows-${firstSeed}-${lastSeed}.json`),JSON.stringify(all)+"\n");
for(let first=0;first<all.length;first+=400){
  const z=geometry(all.slice(first,first+400),pool,hash);
  fs.writeFileSync(path.join(outputs,`geometry-${firstSeed}-${lastSeed}-${String(first).padStart(4,"0")}.json`),JSON.stringify(z)+"\n");
  console.log(first,z.rows,z.subsetTests,z.wordCollisions.length,z.conditionalDyadicCap,z.unusedByCertifiedPool.length);
}
