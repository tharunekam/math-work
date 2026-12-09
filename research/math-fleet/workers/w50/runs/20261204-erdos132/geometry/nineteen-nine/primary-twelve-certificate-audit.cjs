'use strict';
const fs=require('node:fs'),path=require('node:path'),{graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
function audit(dir,minCover=5){const graphs=graphOrbits(12,9,11),required=graphs.map((e,i)=>coverAtMost(e,minCover-1)?-1:i).filter(i=>i>=0),good=new Map(),bounded=new Map();
 if(![4,5,6].includes(minCover)||required.length!==({4:671,5:340,6:40}[minCover])||graphs.length!==786)throw Error('incorrect orbit universe');
 for(const file of fs.readdirSync(dir).sort()){if(!/^primary-twelve-.*\.json$/.test(file)||/aggregate|audit|plan|summary/.test(file))continue;
 const v=JSON.parse(fs.readFileSync(path.join(dir,file),'utf8')),rows=Array.isArray(v)?v:v.rows||[v];for(const r of rows){if(!Number.isInteger(r.i)||!Number.isInteger(r.nodes)||!Number.isInteger(r.frontier))continue;
 if(!required.includes(r.i))continue;if(r.nodes<1||r.frontier<0||r.diameters!==undefined&&r.diameters!==graphs[r.i].length)throw Error(file+' invalid receipt '+r.i);
 if(r.frontier){const old=bounded.get(r.i);if(!old||r.nodes>old.nodes)bounded.set(r.i,{i:r.i,nodes:r.nodes,frontier:r.frontier,file});continue;}
 if(r.leaves?.complete)throw Error('completed word requires physical classification');
 if((r.gradedWords||[]).length!==(r.leaves?.['exact-nine-color-extension']||0))throw Error('unbalanced classified-word count');
 for(const proof of r.gradedWords||[]){
 const raw=JSON.parse(fs.readFileSync(path.join(dir,proof.fields),'utf8')).find(v=>v.word===proof.word);
 const grades=JSON.parse(fs.readFileSync(path.join(dir,proof.receipt),'utf8')).filter(v=>v.word===proof.word);
 if(!raw||raw.open||!raw.factors?.length||grades.length!==raw.factors.length)throw Error('incomplete field list');
 for(const factor of raw.factors){const grade=grades.find(v=>JSON.stringify(v.f)===JSON.stringify(factor))?.grade;
 if(!grade||!(grade.maximumThrough19<19||grade.at19?.minRare>=2))throw Error('unclosed exact field');}
 }const old=good.get(r.i);if(!old||r.nodes<old.nodes)good.set(r.i,{i:r.i,edges:graphs[r.i].length,nodes:r.nodes,file});}}
 const remaining=required.filter(i=>!good.has(i)),certificates=[...good.values()].sort((a,b)=>a.i-b.i);
 return {enumerated:graphs.length,minCover,belowMinimum:graphs.length-required.length,required:required.length,closed:good.size,nodes:certificates.reduce((a,r)=>a+r.nodes,0),remaining:remaining.map(i=>bounded.get(i)||{i}),certificates};}
module.exports={audit};if(require.main===module){const r=audit(process.argv[2]||__dirname,Number(process.argv[3]||5));console.log(JSON.stringify(r));if(r.remaining.length)process.exitCode=1;}
