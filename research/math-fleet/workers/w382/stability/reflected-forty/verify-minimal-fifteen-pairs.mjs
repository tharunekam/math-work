import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(new URL('./minimal-fifteen-pair-obstruction.json',import.meta.url),'utf8'));
function minimalCoreWitnesses(n,sites){
 const results=[];
 for(const lost of [null,...sites]){
  const used=sites.filter(x=>x!==lost),ix=new Map(used.map((x,j)=>[x,j]));
  const clauses=[];for(let d=1;3*d<2*n;d++)for(let a=1;a+3*d<=2*n;a++){
   let p=0,h=0,all=true;for(let k=0;k<4;k++){const x=a+k*d,i=Math.min(x,2*n+1-x);if(!ix.has(i)){all=false;break;}if(x<=n)p|=1<<ix.get(i);else h|=1<<ix.get(i);}
   if(all&&!(p&h))clauses.push([p,h]);
  }
  let count=0,first;for(let sel=0;sel<2**used.length;sel++){let ok=true;for(const [p,h]of clauses)if((sel&p)===p&&!(sel&h)){ok=false;break;}if(ok){count++;if(!first)first=used.map((x,j)=>sel&(1<<j)?x:2*n+1-x).sort((a,b)=>a-b);}}
  results.push({removed:lost,clauses:clauses.length,count,witness:first||null});
 }
 return results;
}
assert.deepEqual(minimalCoreWitnesses(45,data.sites),data.deletions);
assert.equal(data.deletions[0].count,0);
for(const row of data.deletions.slice(1)){
 const S=row.witness;assert.equal(new Set(S).size,14);assert(row.count>0);
 for(const x of S){assert(data.sites.includes(Math.min(x,91-x)));assert.notEqual(Math.min(x,91-x),row.removed);assert(!S.includes(91-x));}
 for(let d=1;3*d<90;d++)for(let a=1;a+3*d<=90;a++)assert(![a,a+d,a+2*d,a+3*d].every(x=>S.includes(x)));
}
console.log(data.deletions.map(x=>[x.removed,x.count]));
