"use strict";
const fs=require("node:fs"),path=require("node:path");
const {makePairRing,cliqueMax}=require("./verify-composite-lucas-fibers.js");
const {candidateCollisionGraph,colorCandidates,gapPlan,scheduleGaps}=require("./verify-two-color-gaps.js");
function gcdPair(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function assessGapStage(C,graphs,order,levels,range,levelName){
 const stage=levels.find(z=>z.name===levelName);if(!stage)throw Error("missing stage");
 const covered=new Uint8Array(stage.new_end),bad=new Set(),factors=new Set();
 for(const r of range){if(r.begin<0||r.end>order.length||r.end<=r.begin||String(order[r.begin])!==r.left||String(order[r.end-1])!==r.right||r.gcd!=="1"||r.groups.length!==Math.ceil((r.end-r.begin)/128))throw Error("gap range");
  let prod=1n;for(const q of r.groups)prod=prod*BigInt(q)%C;
  if(prod!==BigInt(r.product)||gcdPair(C,prod)!==1n)throw Error("product");
  for(let i=r.begin;i<Math.min(covered.length,r.end);i++)if(covered[i]++)throw Error("duplicate covered index");
  for(const [i,q,v] of r.bad){if(i<r.begin||i>=r.end||String(order[i])!==q||BigInt(v)<=1n||C%BigInt(v)!==0n)throw Error("bad gcd position");bad.add(BigInt(q));if(BigInt(v)!==C)factors.add(v);}
 }
 if(covered.some(k=>k!==1))throw Error("stage not complete");
 const avail=new Set(order.slice(0,stage.new_end)),{f,D}=makePairRing(C,[23,31]),phases=[];
 for(const g of graphs){const Z=Array.from({length:D},(_,i)=>f[6*i+g.phase]**2n%C);
  function cap(parts){let count=0;for(const block of parts){const edges=[];for(let i=0;i<block.length;i++)for(let j=i+1;j<block.length;j++){const x=(Z[block[i]]-Z[block[j]]+C)%C,low=x<=C-x?x:C-x;if(!x||!avail.has(low)||bad.has(low))edges.push([i,j]);}count+=cliqueMax(block.length,edges);}return count;}
  if(levelName==="partial"){const sums={};for(const q of [23,31])sums[q]=Array.from({length:D/q},(_,c)=>cap(colorCandidates(g,Array.from({length:q},(_,i)=>c+i*D/q))));
   phases.push({phase:g.phase,class_caps:sums,one_free:[Math.max(...sums[23]),Math.max(...sums[31])],full:Math.min(...[23,31].map(q=>sums[q].reduce((x,y)=>x+y)))});
  }else{const chunks={blocks45:45,blocks90:90,blocks180:180,colors:357},parts=gapPlan([g],chunks[levelName],false)[0].parts;
   if(parts.flat().length!==D||new Set(parts.flat()).size!==D)throw Error("missing digit");phases.push({phase:g.phase,full:cap(parts)});}
 }
 return {level:levelName,required_prefix:stage.new_end,phases,proper_factors:[...factors]};
}
module.exports={assessGapStage};
if(require.main===module){const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),C=BigInt(read("composite-2139-source.json").residual);
 const graphs=[0,1].map(j=>candidateCollisionGraph(C,[23,31],j)),{result,levels}=scheduleGaps(C,graphs);
 for(const f of process.argv.slice(2)){const a=read(f),b=assessGapStage(C,graphs,result,levels,a.files.map(read),a.bounds.level);if(JSON.stringify(a.bounds)!==JSON.stringify(b))throw Error("stage replay");console.log(f,b.phases);}}
