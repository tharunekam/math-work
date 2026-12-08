"use strict";
function checkSubsets(profiles,sources,rootReceipts,group,cache=new Map()){
 const units=new Set(group),roots=new Set(rootReceipts.map(String)),byCharacter=new Map();
 for(const spec of sources){const pool=new Set(spec.pool.map(String));for(const q of spec.d.map(String)){const arr=byCharacter.get(q)||[];arr.push(pool);byCharacter.set(q,arr);}}
 const result={rows:profiles.length,subsets:0,compatible:0,rootKnown:0,traceExcluded:0,open:0,clear:0},book=new Map();
 for(const [i,row] of profiles.entries()){
  let tips=[31n,223n,607n];for(const n of row){const q=BigInt(n);tips=tips.filter(p=>(q+1n)%p!==0n);tips.push(q);}
  const count=1<<tips.length,mods=new Uint16Array(count);mods[0]=1;
  for(let j=0;j<tips.length;j++){const len=1<<j,base=Number(tips[j]%6656n);for(let n=0;n<len;n++)mods[n+len]=mods[n]*base%6656;}
  result.subsets+=count;let missing=0;
  for(let mask=0;mask<count;mask++){if(!units.has(mods[mask]))continue;result.compatible++;
   const selected=tips.filter((_,j)=>(mask>>j)&1),product=String(selected.reduce((a,b)=>a*b,1n));
   let verdict=cache.get(product);if(!verdict){const labels=selected.map(String);verdict=roots.has(product)?'rootKnown':labels.some(q=>(byCharacter.get(q)||[]).some(pool=>labels.every(p=>pool.has(p))))?'traceExcluded':'open';cache.set(product,verdict);}
   result[verdict]++;if(verdict==='open'){missing++;let obj=book.get(product);if(!obj){obj={product,factors:selected.map(String),occurrences:0,exampleRow:i};book.set(product,obj);}obj.occurrences++;}
  }if(!missing)result.clear++;
 }
 return {result,products:[...book.values()].sort((a,b)=>BigInt(a.product)<BigInt(b.product)?-1:1)};
}
module.exports={checkSubsets};
