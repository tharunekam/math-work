'use strict';
const fs=require('node:fs'),path=require('node:path'),{graphOrbits}=require('./diameter-blocks.cjs');
function audit(dir=__dirname){const graphs=graphOrbits(13,9,11),closed=new Map(),bounded=new Map();
 function add(file,r){if(!Number.isInteger(r.i)||r.i<0||r.i>=graphs.length||!Number.isInteger(r.nodes)||r.nodes<1||!Number.isInteger(r.frontier)||r.frontier<0)return;
  if(r.diameters!==undefined&&r.diameters!==graphs[r.i].length)throw Error('edge count '+file+' '+r.i);
  if(r.frontier){if(!bounded.has(r.i)||bounded.get(r.i).nodes<r.nodes)bounded.set(r.i,{...r,file});return;}if(r.leaves?.complete)throw Error('complete rank word without physical verification');
  const prior=closed.get(r.i);if(!prior||file.startsWith('primary-thirteen-final-')||r.nodes<prior.nodes)closed.set(r.i,{i:r.i,edges:graphs[r.i].length,nodes:r.nodes,file});}
 for(const file of fs.readdirSync(dir).sort()){if(!/^primary-thirteen-.*\.json$/.test(file)||/plan|aggregate|audit|summary/.test(file))continue;const v=JSON.parse(fs.readFileSync(path.join(dir,file),'utf8'));
  if(Array.isArray(v)){for(const r of v)if(r&&typeof r==='object')add(file,r);}else if(v.i!==undefined)add(file,v);else if(file==='primary-thirteen-grouped-progress-1.json')for(const [i,nodes]of v.closed)add(file,{i,nodes,frontier:0});}
 const remaining=graphs.map((_,i)=>i).filter(i=>!closed.has(i));const byEdges={};for(const r of closed.values())byEdges[r.edges]=(byEdges[r.edges]||0)+1;
 return {orbits:graphs.length,closed:closed.size,byEdges,nodes:[...closed.values()].reduce((x,r)=>x+r.nodes,0),remaining:remaining.map(i=>({i,edges:graphs[i].length,...(bounded.has(i)?{nodes:bounded.get(i).nodes,frontier:bounded.get(i).frontier}:{})})),certificates:[...closed.values()].sort((a,b)=>a.i-b.i)};}
module.exports={audit};if(require.main===module){const v=audit(process.argv[2]||__dirname);console.log(JSON.stringify(v));if(v.remaining.length)process.exitCode=1;}
