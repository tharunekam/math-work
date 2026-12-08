"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const read=p=>JSON.parse(fs.readFileSync(p,"utf8")),dir=__dirname,root=path.resolve(dir,"../../../..");
const {geometry}=require(path.join(root,"rank-five-18-spare/geometry.cjs"));
const {extended,seed}=require(path.join(root,"replay-rank-five-2p50.cjs"));
const {subsetCheck}=require(path.join(root,"rank-five-shorter/compatible-subsets/subset-obstructions.cjs"));
const get=p=>read(path.join(root,p)),prior=get("rank-five-shorter/compatible-subsets/plan.json"),twenty=get("rank-five-20-spare/plan.json"),recent=get("rank-five-19-boundaries/tight/named-geometry/obstruction-plan.json");
const poolFiles=["rank-five-18-spare/trace-plan.json","rank-five-shorter/late-18/trace-plan.json","rank-six-shorter/short-geometry.json","rank-six-34-directed/extended-geometry.json","rank-six-spare35-geometry.json"];
const sources=prior.sourcePools.map((x,i)=>({pool:get(poolFiles[i]).pool,d:x.availableCharacters}));
for(const v of [...twenty.characters,...recent.characters])sources.push({pool:v.tips,d:[v.d]});
const roots=[...prior.previouslyExcludedTipProducts,...prior.orderedRemainingProducts,get("rank-five-shorter/symbolic/early/new-tip-root.json").tip,...twenty.roots,...recent.roots];
const priorPool=[...get("rank-five-21-regular/complete.json").pool,...get("rank-five-20-spare/extended-pool.json").newMarks,...get("rank-five-19-boundaries/tight/named-geometry/pool-bound.json").extra];
const parent=path.dirname(dir),cache=new Map(),rows=[];
for(const fn of fs.readdirSync(parent).filter(x=>/^rows-\d+\.json$/.test(x)).sort())for(const [s,i,n,l,u,decision,k,v] of read(path.join(parent,fn)).records){if(decision!=="forced")continue;
 if(!cache.has(s))cache.set(s,extended.boundedExtension(seed.kept.slice(s,s+1),21,2**50-1).survivors.filter(r=>r.length===18));const r=cache.get(s)[i].map(String);for(const q of v.named)rows.push([...r,n,q]);}
const h=s=>crypto.createHash("sha256").update(s).digest("hex");const spans=read(path.join(dir,"word-ranges.json"));
for(const x of spans){const sub=rows.slice(x.start,x.start+x.rows),g=geometry(sub,priorPool,h),c=subsetCheck(sub,sources,roots,g.group);
 assert.deepEqual([g.rowsHash,g.rowTipHash,g.subsetTests,g.lowWordMatches,g.wordCollisions,g.conditionalDyadicCap,c.counter],[x.sha256,x.tipSha256,x.tests,x.low,x.full,x.cap,x.subset]);}
assert.equal(rows.length,8751);console.log("Verified",rows.length,"rows with directed word and character screening.");
