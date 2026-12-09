'use strict';
const fs=require('node:fs'),path=require('node:path'),{graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
function audit(dir){const graphs=graphOrbits(12,9,11),required=graphs.map((e,i)=>coverAtMost(e,3)?-1:i).filter(i=>i>=0),good=new Map(),bounded=new Map();
 if(required.length!==671||graphs.length!==786)throw Error('incorrect orbit universe');
 for(const file of fs.readdirSync(dir).sort()){if(!/^primary-twelve-.*\.json$/.test(file)||/aggregate|audit|plan|summary/.test(file))continue;
 const v=JSON.parse(fs.readFileSync(path.join(dir,file),'utf8')),rows=Array.isArray(v)?v:v.rows||[v];for(const r of rows){if(!Number.isInteger(r.i)||!Number.isInteger(r.nodes)||!Number.isInteger(r.frontier))continue;
 if(!required.includes(r.i)||r.nodes<1||r.frontier<0||r.diameters!==undefined&&r.diameters!==graphs[r.i].length)throw Error(file+' invalid receipt '+r.i);
 if(r.frontier){const old=bounded.get(r.i);if(!old||r.nodes>old.nodes)bounded.set(r.i,{i:r.i,nodes:r.nodes,frontier:r.frontier,file});continue;}
 if(r.leaves?.complete)throw Error('completed word requires physical classification');const old=good.get(r.i);if(!old||r.nodes<old.nodes)good.set(r.i,{i:r.i,edges:graphs[r.i].length,nodes:r.nodes,file});}}
 const remaining=required.filter(i=>!good.has(i)),certificates=[...good.values()].sort((a,b)=>a.i-b.i);
 return {enumerated:graphs.length,coverBelowFour:graphs.length-required.length,required:required.length,closed:good.size,nodes:certificates.reduce((a,r)=>a+r.nodes,0),remaining:remaining.map(i=>bounded.get(i)||{i}),certificates};}
module.exports={audit};if(require.main===module){const r=audit(process.argv[2]||__dirname);console.log(JSON.stringify(r));if(r.remaining.length)process.exitCode=1;}
