// Replay the original one-dimensional progressions and verify disjoint anchor families.
import {readFileSync,writeFileSync} from "node:fs";
function auditAnchors(records){
  const physical=Array.from({length:90},(_,i)=>i),known=new Set(),families=[];
  let subsets=0,blockers=0;const histogram={};
  for(const record of records){
    const M=BigInt(record.centre),support=physical.filter(i=>(M/(2n**BigInt(i)))%2n===1n);
    if(M<0n||M>=2n**90n||support.length!==40||known.has(record.centre))throw Error("bad named 40-set");
    known.add(record.centre);const S=new Set(support);
    for(const i of support)for(const j of support)if(j>i&&S.has(2*j-i)&&S.has(3*j-2*i))throw Error("progression in 40-set");
    const A=new Set(record.anchor),blocked=new Set();
    if(A.size!==record.size||!record.anchor.every(i=>S.has(i)))throw Error("bad anchor");
    for(const [y,a,b,c,d] of record.obstructions){
      if(!physical.includes(y)||S.has(y)||blocked.has(y)||!(0<=a&&a<b&&d<90&&b-a===c-b&&c-b===d-c))throw Error("bad obstruction");
      const row=[a,b,c,d];if(!row.includes(y)||!row.every(x=>x===y||A.has(x)))throw Error("anchor has no blocking row");
      blocked.add(y);blockers++;
    }
    if(blocked.size!==50)throw Error("uncovered exterior site");
    for(const [prev,oldAnchor] of families){
      if(record.anchor.every(x=>prev.has(x))||oldAnchor.every(x=>S.has(x)))throw Error("overlapping anchor families");
    }
    families.push([S,record.anchor]);subsets+=2**(40-A.size);
    histogram[A.size]=(histogram[A.size]||0)+1;
  }
  return {centres:records.length,checked_geometric_rows:blockers,anchor_sizes:histogram,distinct_selection_count:subsets,interval:[1,90],input_coordinates:"zero-based",scope:"Every four-term-progression-free subset retaining a listed anchor lies inside the corresponding named 40-set. Every intermediate subset is progression-free. The families are pairwise disjoint."};
}
const [input,output]=process.argv.slice(2);
const result=auditAnchors(JSON.parse(readFileSync(input)));
writeFileSync(output,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result));