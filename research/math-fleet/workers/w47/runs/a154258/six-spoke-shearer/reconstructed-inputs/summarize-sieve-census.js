"use strict";
function summarizeRows(rows,expected,requireHighest){
 const ordered=rows.slice().sort((a,b)=>a.i-b.i);
 if(ordered.length!==expected||ordered.some((r,i)=>r.i!==i))throw Error("missing or duplicate optimization case");
 const strata=[0,1].map(p=>{const selected=ordered.filter(r=>r.p===p),counts={},high=[];let orientation_count=0,allocation_count=0;
  for(const r of selected){
   if(r.survivors.length!==43||r.survivors.some(x=>!Number.isSafeInteger(x))||r.N<1||r.survivors.some((x,i)=>i>0&&x>r.survivors[i-1]))throw Error("invalid survivor sequence "+r.i);
   const k=r.survivors.reduce((n,x,i)=>x>0?i:n,-1);if(k<0||r.survivors[r.independent_budget]!==r.independent_numerator||(requireHighest&&r.independent_budget!==k))throw Error("independent allocation mismatch "+r.i);
   counts[k]=(counts[k]||0)+1;orientation_count+=r.orientations;allocation_count+=r.endpoints;high.push({i:r.i,budget:k,numerator:r.survivors[k],orientations:r.orientations,allocations:r.endpoints});
  }
  return {p,cases:selected.length,orientation_count,allocation_count,uniform_budget:Math.min(...high.map(r=>r.budget)),distribution:counts,rows:high};});
 return {strata};
}
module.exports={summarizeRows};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),[mode,summary,...files]=process.argv.slice(2),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));const z=summarizeRows(files.flatMap(read),56,mode==="highest");if(JSON.stringify(z)!==JSON.stringify(read(summary)))throw Error("summary discrepancy");console.log(z.strata.map(x=>[x.p,x.uniform_budget,x.distribution,x.orientation_count,x.allocation_count]));}
