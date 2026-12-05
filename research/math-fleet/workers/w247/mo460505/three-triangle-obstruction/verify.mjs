import fs from 'node:fs';
import assert from 'node:assert/strict';
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const original=read('ambient-lines.txt').trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
const proof=JSON.parse(read('witnesses.json'));
const key=s=>s.slice().sort((a,b)=>a-b).join(',');
function checkPairs(rows){const T=new Map();for(const r of rows){assert.equal(r.length,3);assert.equal(new Set(r).size,3);assert(r.every(x=>Number.isInteger(x)&&x>=0&&x<133));for(let j=0;j<3;j++){let pair=key([r[j],r[(j+1)%3]]),t=r[(j+2)%3];assert(!T.has(pair)||T.get(pair)===t);T.set(pair,t);}}return T;}
function hull(seed,T){const q=[...new Set(seed)],s=new Set(q);for(let i=1;i<q.length;i++)for(let j=0;j<i;j++){const t=T.get(key([q[i],q[j]]));if(t!==undefined&&!s.has(t)){q.push(t);s.add(t);}}return q.sort((a,b)=>a-b);}
const table=checkPairs(original);assert.equal(original.length,406);assert.equal(table.size,1218);
const partial=proof.seeds.map(s=>hull(s,table));assert.deepEqual(partial.map(s=>s.length),[6,11,10]);
for(const [i,j,forced] of [[0,1,[15,79,108]],[1,2,[15,53,79]]]){
 const shared=partial[i].filter(x=>partial[j].includes(x));assert.deepEqual(shared,forced);
 assert(hull(partial[i].concat(partial[j]),table).length>13);
}
assert.equal(proof.simultaneousPairCompletions.length,3);
const pairSets=[];
for(const w of proof.simultaneousPairCompletions){
 const [a,b]=w.planes;const all=checkPairs(original.concat(a.lines,b.lines));
 for(const q of w.planes){assert.equal(q.points.length,13);assert.equal(new Set(q.points).size,13);assert.equal(q.lines.length,26);assert(q.lines.every(r=>r.every(x=>q.points.includes(x))));assert.equal(checkPairs(q.lines).size,78);assert.deepEqual(hull(q.seed,all),q.points);}
 const common=a.points.filter(x=>b.points.includes(x));assert.deepEqual(common,w.commonLine);
 assert(a.lines.some(r=>key(r)===key(common)));assert(b.lines.some(r=>key(r)===key(common)));
 pairSets.push(w.seeds.map(s=>proof.seeds.findIndex(t=>key(s)===key(t))).sort((a,b)=>a-b).join(','));
}
assert.deepEqual(pairSets.sort(),['0,1','0,2','1,2']);console.log('Three literal pair completions pass; the three simultaneous seeds require two distinct thirds on 15,79.');
