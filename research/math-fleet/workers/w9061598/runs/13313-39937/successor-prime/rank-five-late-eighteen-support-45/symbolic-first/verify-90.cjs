"use strict";const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const dir=__dirname,{joins,scanNear}=require("./replay.cjs"),read=x=>JSON.parse(fs.readFileSync(path.join(dir,x)));
const chunks=fs.readdirSync(dir).filter(x=>/^scan-\d+\.json$/.test(x)).sort().map(read),rows=chunks.flat();assert.equal(rows.length,668);let count=0,divisions=0;
for(const [i,r]of rows.entries()){assert.equal(r.i,i);assert.equal(r.first,joins[i][0]);assert.equal(r.last,joins[i][1]);assert.equal(r.count,Number(r.last)-Number(r.first)+1);assert.deepEqual(r.hits,[]);count+=r.count;divisions+=r.divisions;}
if(process.argv.includes("--full"))for(const x of chunks)assert.deepEqual(scanNear(joins,x[0].i,x.at(-1).i+1),x);
assert.equal(count,325265969);assert.equal(divisions,65805333);console.log(count,divisions,"no cofactor divisor");
