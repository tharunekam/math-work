"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {subsetCheck}=require("../../../rank-five-shorter/compatible-subsets/subset-obstructions.cjs");
const read=n=>JSON.parse(fs.readFileSync(path.join(n.startsWith("results/")?__dirname:path.resolve(__dirname,"../../.."),n),"utf8"));
const prior=read("rank-five-shorter/compatible-subsets/plan.json"),twenty=read("rank-five-20-spare/plan.json");
const poolFiles=["rank-five-18-spare/trace-plan.json","rank-five-shorter/late-18/trace-plan.json","rank-six-shorter/short-geometry.json","rank-six-34-directed/extended-geometry.json","rank-six-spare35-geometry.json"];
const sources=prior.sourcePools.map((z,i)=>({pool:read(poolFiles[i]).pool,d:z.availableCharacters}));
for(const [i,z] of twenty.characters.entries()){
 const rec=read("rank-five-20-spare/matrix-characters.json")[i];
 assert.equal(rec.d,z.d);assert.equal(rec.gcd,"1");sources.push({pool:z.tips,d:[z.d]});
}
const roots=[...prior.previouslyExcludedTipProducts,...prior.orderedRemainingProducts,read("rank-five-shorter/symbolic/early/new-tip-root.json").tip,...twenty.roots];
const group=read("results/geometry-25-26-0000.json").group;
const files=fs.readdirSync(path.join(__dirname,"results")).filter(x=>/^rows-\d+-\d+\.json$/.test(x)).sort((a,b)=>Number(a.split("-")[1])-Number(b.split("-")[1]));
const out=path.join(__dirname,"obstructions");fs.mkdirSync(out,{recursive:true});
for(const f of files){const rows=read("results/"+f);
 for(let i=0;i<rows.length;i+=200){let r=subsetCheck(rows.slice(i,i+200),sources,roots,group);const name=f.replace("rows","part").replace(".json","-"+i+".json");
 fs.writeFileSync(path.join(out,name),JSON.stringify(r)+"\n");console.log(name,JSON.stringify(r.counter),r.products.length);}
}
