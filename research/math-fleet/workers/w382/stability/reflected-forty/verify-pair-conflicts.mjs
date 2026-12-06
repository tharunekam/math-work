import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {makePairSearch} from './skew-pair-conflicts.mjs';
import {prefixes} from './core-pruned-reflection-search.mjs';
function plan(data,prefixes){let missing=[];for(const p0 of prefixes())for(const a of [2,1,-1])for(const b of [2,1,-1]){const p=[...p0,[25,a],[9,b]];if(p.find(t=>t[1]!==2)?.[1]===-1)continue;if(!data.archived.some(row=>row.prefix.every((v,i)=>v[0]===p[i][0]&&v[1]===p[i][1])))missing.push(p)}return missing}
function verifySmall(makePairSearch){
 let tested=0;
 for(let n=2;n<=10;n++){
  const valid=[];
  function enumerate(i,picked){
   if(i<=n){enumerate(i+1,picked);enumerate(i+1,[...picked,i]);enumerate(i+1,[...picked,2*n+1-i]);return;}
   const s=new Set(picked);for(const x of s)for(let d=1;x+3*d<=2*n;d++)if(s.has(x+d)&&s.has(x+2*d)&&s.has(x+3*d))return;
   valid.push(picked);
  }enumerate(1,[]);
  const pr=[[]];for(const x of [-1,1,2])for(const y of [-1,1,2])pr.push([[1,x],[2,y]]);
  for(const prefix of pr){
   const good=valid.filter(w=>prefix.every(([i,o])=>o===2?!w.includes(i)&&!w.includes(2*n+1-i):w.includes(o===1?i:2*n+1-i)));
   const best=good.reduce((v,w)=>Math.max(v,w.length),-1);
   for(const target of [Math.max(1,best-1),Math.max(1,best),best+1]){
    const out=makePairSearch(n,target)(prefix);
    if(Boolean(out.found)!==(target<=best))throw Error('wrong decision '+JSON.stringify({n,target,prefix,best,out}));
    if(out.found&&!good.some(w=>w.length===out.found.length&&w.every(v=>out.found.includes(v))))throw Error('invalid witness');
    tested++;
   }
  }
 }return tested;
}
const data=JSON.parse(readFileSync(new URL('./skew38-search-data.json',import.meta.url)));
const remaining=plan(data,prefixes);
assert.equal(remaining.length,141);
if(process.argv[2]==='check'){
  console.log('Small exhaustive comparisons',verifySmall(makePairSearch));
}else{
  const start=Number(process.argv[2]||0),stop=Number(process.argv[3]||remaining.length);
  assert.ok(Number.isInteger(start)&&Number.isInteger(stop)&&start>=0&&stop<=remaining.length&&start<=stop);
  const solve=makePairSearch(45,38),results=[];
  for(let i=start;i<stop;i++){
    const result=solve(remaining[i]);
    results.push({index:i,...result});
    console.log(i,result.nodes,result.found);
    if(result.found)break;
  }
  writeFileSync('pair-search-'+start+'-'+stop+'.json',JSON.stringify(results)+'\n');
}
