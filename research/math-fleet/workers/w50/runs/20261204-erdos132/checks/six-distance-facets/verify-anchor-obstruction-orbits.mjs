// node verify-anchor-obstruction-orbits.mjs four-hue-seven.gram anchored-five-hue.gram
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
const records = name => readFileSync(name,"utf8").split(/\r?\n/).filter(row=>row&&!row.startsWith("#")).map(row=>row.split(":")[0]);
const lower=records(process.argv[2]), upper=records(process.argv[3]);
const tables = new Map();
function slots(n){
  if(tables.has(n))return tables.get(n);
  function permutations(rs){return rs.length ? rs.flatMap((x,k)=>permutations(rs.filter((_,i)=>i!==k)).map(p=>[x,...p])) : [[]];}
  const edge=(i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;};
  const orders=permutations(Array.from({length:n},(_,i)=>i)).map(p=>{
    let row=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)row.push(edge(p[i],p[j]));return row;
  });
  tables.set(n,orders);return orders;
}
function signature(word){
  const n=(1+Math.sqrt(1+8*word.length))/2;assert(Number.isInteger(n)&&n<=7);
  const vals=[...word].map(Number), colors=Array(5), orders=slots(n);
  let best=Infinity;
  for(const p of orders){let next=0,code=0;colors.fill(-1);
    for(const i of p){const c=vals[i];assert(c>=0&&c<5);if(colors[c]<0)colors[c]=next++;code=5*code+colors[c];}
    if(code<best)best=code;
  }
  assert(Number.isSafeInteger(best));return n+"/"+best;
}
const lowerOrbits=new Map(lower.map((w,i)=>[signature(w),i])),upperOrbits=new Map(),overlap=[];
assert.equal(lowerOrbits.size,5070);
for(const [i,w] of upper.entries()){
  const s=signature(w);assert(!upperOrbits.has(s));upperOrbits.set(s,i);
  if(lowerOrbits.has(s))overlap.push({upper_index:i,upper_word:w,lower_index:lowerOrbits.get(s),lower_word:lower[lowerOrbits.get(s)],colors:new Set(w).size});
}
assert.equal(upperOrbits.size,510);assert.equal(overlap.length,14);
assert(overlap.every(r=>r.colors===4&&r.upper_word.length===15));
console.log(JSON.stringify({lower:lowerOrbits.size,upper:upperOrbits.size,raw_records:5580,
  inequivalent_obstructions:lowerOrbits.size+upperOrbits.size-overlap.length,overlap},null,2));
