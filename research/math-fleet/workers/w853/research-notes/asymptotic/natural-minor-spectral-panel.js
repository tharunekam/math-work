'use strict';
const fs=require('node:fs'),{dimension}=require('./natural-omitted-signed-cubic');
function verify(files){const rows=[];
 for(const file of files){const data=JSON.parse(fs.readFileSync(file,'utf8'));const values=Array.isArray(data)?data:data.rows;
  for(const z of values){const n=z.order, stats={...z.stats,tagged:true,fourthTraceLowerUnits:z.traceLower[1]};
   const panel=[12,14,16,18,20,22,24,26].map(k=>dimension(n,k,stats)),field={};
   for(const key of ['K1','K2','halfRange2']){const best=panel.reduce((a,b)=>a[key]<=b[key]?a:b);
      field[key]={upper:best[key],cutoff:best.cutoff};}
   rows.push({order:n,field});}}
 return rows;}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(process.argv.slice(2)),null,2));
