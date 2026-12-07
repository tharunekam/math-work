function verifyFiveHoleTransfers(entries,intervals){
 function vertices(mask){return Array.from({length:13},(_,v)=>v).filter(v=>mask>>v&1);}
 const pairs=[],idx=Array.from({length:13},()=>Array(13));
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){idx[i][j]=idx[j][i]=pairs.length;pairs.push([i,j]);}
 const r=Array.from({length:13},(_,v)=>v<2?38:37),out=[];
 for(const entry of entries){
  if(entry.special_count!==2||entry.signatures.length!==13)throw Error("wrong signed-degree mark");
  const holes=Array.from({length:5},(_,h)=>entry.signatures.reduce((mask,s,v)=>mask|((s>>h&1)<<v),0));
  if(holes.some(h=>vertices(h).length!==3)||new Set(holes).size!==5)throw Error("invalid hole shape");
  const bounds=intervals[entry.index],lo=(i,j)=>bounds.lower[idx[i][j]],hi=(i,j)=>bounds.upper[idx[i][j]];
  const cuts=[];
  for(let d=2;d<13;d++){
   const retained=holes.filter(h=>!(h>>d&1));
   if(retained.length===2)cuts.push({kind:"E126/H2",removed:[d],holes:retained});
   if(retained.length!==3)continue;
   if(retained.some((h,i)=>retained.some((g,j)=>i!==j&&Boolean(h&g))))continue;
   if(r.some((val,k)=>k!==d&&(lo(k,d)!==val-31||hi(k,d)!==val-31)))continue;
   cuts.push({kind:"regular E127/H3 disjoint",removed:[d],holes:retained});
  }
  for(let i=2;i<13;i++)for(let j=i+1;j<13;j++){
   const retained=holes.filter(h=>!(h>>i&1)&&!(h>>j&1));
   if(retained.length!==1||lo(i,j)!==6||hi(i,j)!==6)continue;
   const hole=retained[0],upper=vertices(hole).map(k=>r[k]-lo(k,i)-lo(k,j)+2);
   if(upper.every(value=>value<=27))cuts.push({kind:"E94/H1 with three degree-27 hole vertices",removed:[i,j],holes:retained,maximum_hole_degrees:upper});
  }
  out.push({index:entry.index,special_count:entry.special_count,signatures:entry.signatures,holes,cuts});
 }
 return out;
}
const result=verifyFiveHoleTransfers(require("./canonical-48.json"),require("./intervals-92.json"));
require("node:assert/strict").deepEqual(result,require("./projection-results.json"));
console.log(JSON.stringify(result,null,2));
