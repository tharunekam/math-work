import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {prefixes,reflectedSearchWithCores} from './core-pruned-reflection-search.mjs';

const path=name=>new URL(name,import.meta.url);
const data=JSON.parse(readFileSync(path('./skew38-search-data.json')));
const {archived,cores,example}=data;
function inspect(w,minSize){
  const s=new Set(w);assert.ok(s.size===w.length && w.length>=minSize);
  for(const a of s){
    assert.ok(Number.isInteger(a)&&a>=1&&a<=90&&!s.has(91-a));
    for(let d=1;a+3*d<=90;d++)assert.ok(!(s.has(a+d)&&s.has(a+2*d)&&s.has(a+3*d)));
  }
}
inspect(example,37);
assert.equal(archived.length,101);
for(const r of archived){assert.ok(r.n===45&&r.maxHoles===7&&r.useReflection);assert.ok(r.counts.every(x=>x===0)&&r.found.length===0);}
const keys=p=>p.map(x=>x.join('/')).join(',');
const second=process.argv[2],part=Number(process.argv[3]||0),parts=Number(process.argv[4]||1);
assert.ok(Number.isInteger(parts)&&parts>=1&&Number.isInteger(part)&&part>=0&&part<parts);
const archivedKeys=new Set(archived.map(r=>keys(r.prefix)));
assert.equal(archivedKeys.size,archived.length);
const all=[],covered=new Set(),missing=[];
for(const prefix of prefixes())for(const a of [2,1,-1])for(const b of [2,1,-1]){
  const p=[...prefix,[25,a],[9,b]];if(p.find(t=>t[1]!==2)?.[1]===-1)continue;
  const hits=archived.filter(row=>row.prefix.every((v,i)=>v[0]===p[i][0]&&v[1]===p[i][1]));
  assert.ok(hits.length<=1);
  if(hits.length)covered.add(keys(hits[0].prefix));else missing.push(p);
  all.push(p);
}
assert.equal(all.length,365);assert.equal(covered.size,archived.length);
let nodes=0,examined=0;const rows=[];
if(second==='archive'){
  for(const r of archived.filter((_,i)=>i%parts===part)){
    const actual=reflectedSearchWithCores(45,7,cores,r.prefix,true,true);
    assert.deepEqual(actual,r);nodes+=r.nodes;examined++;
  }
}else if(second==='resume'){
  for(const p of missing.filter((_,i)=>i%parts===part)){
    const r=reflectedSearchWithCores(45,7,cores,p,true,true);rows.push(r);nodes+=r.nodes;examined++;
    console.log('visited',examined,'prefixes;',nodes,'nodes');
    if(r.found.length){r.found.forEach(w=>inspect(w,38));break;}
  }
}else if(second!=='plan')throw Error('expected plan, archive or resume');
const result={part,parts,mode:second,all:all.length,covered:all.length-missing.length,missing:missing.length,examined,nodes,rows};
console.log(JSON.stringify({...result,rows:undefined}));
if(second!=='plan')writeFileSync('skew38-'+second+'-'+part+'.json',JSON.stringify(result));
