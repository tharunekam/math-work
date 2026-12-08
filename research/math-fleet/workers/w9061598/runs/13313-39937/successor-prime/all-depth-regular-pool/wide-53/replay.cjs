"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {packingData}=require("../packing.cjs");
const {wideEngine,seedReceipt}=require("../wide-52/replay.cjs");
const {extended,seed}=require("../../replay-rank-five-2p50.cjs");
const data=packingData(JSON.parse(fs.readFileSync(path.join(__dirname,"../pool-53.json"),"utf8")).labels).rows,scan=wideEngine(data);
if(require.main===module)for(const f of fs.readdirSync(__dirname).filter(x=>/^seeds-\d+-\d+\.json$/.test(x))){for(const row of JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")))assert.deepEqual(seedReceipt(row.seed,extended,seed.kept,data,scan,2**53-1),row);console.log(f);}
