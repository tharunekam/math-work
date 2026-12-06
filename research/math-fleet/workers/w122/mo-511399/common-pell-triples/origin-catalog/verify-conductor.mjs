import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import {gunzipSync} from 'node:zlib';
const sha=b=>createHash('sha256').update(b).digest('hex');
const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8'));
const receipt=await read('./conductor-500000.json'),rank3=await read('../all-origins-rank-three.json');
const mode=process.argv[2]||'summary';
assert.ok(['summary','sources','artifacts'].includes(mode));
let all=0,rank1=0,rank2=0,completed=0,words=0,exact=0,eligible=0;
const ranks=[0,0,0,0],three=[],five=[];
assert.equal(receipt.chunks.length,50);
for(const [i,r] of receipt.chunks.entries()){
 assert.equal(r.chunk,i);assert.equal(r.completed,r.rank1+r.rank2);assert.deepEqual(r.failures,[]);
 assert.equal(r.splitRankCounts[1]||0,r.rank1);assert.equal(r.splitRankCounts[2]||0,r.rank2);
 for(const k of Object.keys(r.splitRankCounts)){assert.ok(['0','1','2','3'].includes(k));ranks[+k]+=r.splitRankCounts[k];}
 assert.equal(r.rankThreeHeaders.length,r.splitRankCounts[3]||0);
 all+=r.allRecords;rank1+=r.rank1;rank2+=r.rank2;completed+=r.completed;words+=r.words;exact+=r.exact;eligible+=r.eligible;three.push(...r.rankThreeHeaders);five.push(...r.five);
 const name=String(i*10000).padStart(5,'0')+'-'+String(i*10000+9999).padStart(5,'0');
 if(mode==='sources'){
  const res=await fetch('https://raw.githubusercontent.com/JohnCremona/ecdata/'+receipt.source+'/allgens/allgens.'+name);assert.ok(res.ok);
  const bytes=Buffer.from(await res.arrayBuffer());assert.equal(sha(bytes),r.allInputSHA256);
  const lines=bytes.toString('utf8').trim().split(/\r?\n/);assert.equal(lines.length,r.allRecords);const dist={},headers=[],selected=[];
  for(const line of lines){const t=line.split(' ');if(!/^\[2,(?:2|4|6|8)\]$/.test(t[5]))continue;dist[t[4]]=(dist[t[4]]||0)+1;if(+t[4]>=3)headers.push(t.slice(0,6).join(' '));if(+t[4]===1||+t[4]===2)selected.push(line);}
  assert.deepEqual(dist,r.splitRankCounts);assert.deepEqual(headers,r.rankThreeHeaders);assert.equal(sha(selected.join('\n')+'\n'),r.selectedInputSHA256);
 }
 if(mode==='artifacts'){
  const bytes=gunzipSync(await readFile('catalog-output/'+name+'.jsonl.gz'));assert.equal(sha(bytes),r.outputSHA256);
  const rows=bytes.toString('utf8').trim().split('\n').map(line=>JSON.parse(line));assert.equal(rows.length,r.completed);
  assert.equal(rows.reduce((a,v)=>a+v.eligible.length,0),r.eligible);
  for(const k of ['words','exact'])assert.equal(rows.reduce((a,v)=>a+v[k],0),r[k]);
  assert.deepEqual(rows.filter(v=>v.five.length).map(v=>[v.label,v.five]),r.five);
 }
}
assert.deepEqual(three,rank3.cases.map(c=>c.line.split(' ').slice(0,6).join(' ')));
const sums={allRecords:all,splitRanks:ranks,completed,rank1,rank2,words,exact,eligible,five};
assert.deepEqual(sums,receipt.counts);
assert.deepEqual(ranks,[45027,50628,6097,20]);assert.equal(all,3064705);assert.equal(completed,56725);
assert.deepEqual(five.map(([label,models])=>[label,models.map(v=>v.abc)]),[['21840f2',[['1','5','26']]]]);
for(const [,models]of five)for(const {abc,marks}of models){assert.equal(marks.length,5);for(const [sx,sy]of marks){const x=BigInt(sx),y=BigInt(sy);assert.ok(x>0n&&y>0n);assert.equal(abc.reduce((n,c)=>n*(1n+BigInt(c)*x),1n),y*y);}}
console.log(JSON.stringify(sums));
