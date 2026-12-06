'use strict';
// node polynomial_bins_demo.js
// Deterministic finite illustration of the infinite construction, with C=1.
const end = 120;
const groups = [
  {rank: 16, scale: 137, stencil: [0,1,4,14,33], collar: 9},
  {rank: 49, scale: 887, stencil: [0,1,4,14,33,54], collar: 25},
  {rank: 98, scale: 9011, stencil: [0,3,8,26,43,107,161], collar: 40},
];
const sites = [], sums = new Set(), reserved = new Set(), blocks = [];
function insert(x) {
  const fresh = new Set();
  function put(s) {
    if (!Number.isSafeInteger(s) || sums.has(s) || fresh.has(s)) return false;
    fresh.add(s); return true;
  }
  if (!put(3*x)) return false;
  for (let i=0;i<sites.length;i++) {
    if (!put(2*x+sites[i])) return false;
    for (let j=0;j<=i;j++) if (!put(x+sites[i]+sites[j])) return false;
  }
  for(const s of fresh) sums.add(s);
  sites.push(x);
  return true;
}
for(const g of groups) {
  const base = Math.floor((g.rank**5+(g.rank+1)**5)/2);
  const block = g.stencil.map(x=>base+g.scale*x);
  if (block[0]-g.collar*g.scale<g.rank**5 ||
      block.at(-1)+g.collar*g.scale>=(g.rank+1)**5) throw Error('collar');
  for (let j=0;j<block.length;j++) {
    if (reserved.has(g.rank+j) || !insert(block[j])) throw Error('skeleton');
    reserved.add(g.rank+j);
  }
  blocks.push(block);
}
let maxOffset=0, skipped=0;
for(let n=1;n<=end;n++) {
  if(reserved.has(n)) continue;
  let x=n**5;
  while(!insert(x)) {
    if(++x>=(n+1)**5) throw Error('bin exhausted');
    skipped++;
  }
  maxOffset=Math.max(maxOffset,x-n**5);
}
const row=[...sites].sort((x,y)=>x-y);
if(row.length!==end) throw Error('wrong rank');
for(let j=0;j<groups.length;j++) {
  const g=groups[j], b=blocks[j]; const start=g.rank-1;
  if(!b.every((x,i)=>x===row[start+i]) ||
     (start>0 && b[0]-row[start-1]<=g.collar*g.scale) ||
     (start+b.length<end && row[start+b.length]-b.at(-1)<=g.collar*g.scale))
    throw Error('rank or collar');
}
for(let n=1;n<=end;n++)
  if(!reserved.has(n) && !(n**5<=row[n-1] && row[n-1]<(n+1)**5))
    throw Error('bin alignment');
// Independent validation enumerates integer sums in sorted order.
const ledger=[];
for(let i=0;i<end;i++) for(let j=i;j<end;j++) for(let k=j;k<end;k++)
  ledger.push(row[i]+row[j]+row[k]);
ledger.sort((x,y)=>x-y);
if(ledger.length!==end*(end+1)*(end+2)/6 ||
   ledger.some((x,i)=>i>0 && ledger[i-1]===x)) throw Error('triple collision');
console.log(JSON.stringify({rank:end,groups,plantedBlocks:blocks,
  reservedRanks:reserved.size,distinctTripleSums:ledger.length,
  finalPoint:row.at(-1),largestFillerOffset:maxOffset,totalRejectedFillers:skipped,row},null,2));
