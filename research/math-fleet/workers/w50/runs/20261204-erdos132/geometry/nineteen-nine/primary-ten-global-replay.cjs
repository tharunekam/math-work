'use strict';
const fs=require('node:fs');
const {catalogue}=require('./primary-ten-no-outsider-catalog.cjs');
const {solve}=require('./primary-ten-global-spokes.cjs');
const summary=require('./primary-ten-catalog-domains.json');
const i=Number(process.argv[2]),path=process.argv[3];
const board=summary.primary.find(row=>row.i===i);
if(!board||!board.edgeMasks.length||!path)throw Error('expected an orbit with surviving local edge masks and an output path');
const cat=catalogue(),rows=board.edgeMasks.map(H=>({H,...solve(i,H,cat)}));
const totals={i,tested:rows.length,nodes:rows.reduce((s,r)=>s+r.nodes,0),models:rows.reduce((s,r)=>s+r.models,0),
 maxEdges:Math.max(...rows.map(r=>r.maxEdges??-1)),positive:rows.filter(r=>r.models).length};
fs.writeFileSync(path,JSON.stringify({totals,rows},null,2)+'\n');
console.log(JSON.stringify(totals));
