import assert from 'node:assert/strict';
import fs from 'node:fs';
import {c11matrices,fastMatrices,buildKAllowed} from './orbit-profiles.mjs';
import {placeK,placeDirectK} from './coordinates.mjs';
const expected=JSON.parse(fs.readFileSync(new URL('three-receipt.json',import.meta.url),'utf8'));
const raw=c11matrices(3,'B',20000);assert(!raw.trunc);assert.equal(raw.out.length,9660);
const classes=fastMatrices(raw.out);assert.deepEqual(classes,expected.classes);
const models=classes.filter(c=>!c.m.some(r=>r.every(v=>v===1)));
const selected=process.argv.length>2?[Number(process.argv[2])]:models.map((_,j)=>j);
for(const j of selected){
 const model=models[j].m,L=buildKAllowed(model,3),pairs=[];
 for(let a=0;a<6;a++)for(let b=0;b<a;b++)pairs.push({a,b,score:model.reduce((s,r)=>s+(r[a]*r[b])**2,0)});
 pairs.sort((x,y)=>y.score-x.score);const {a,b}=pairs[0],rows=[];
 for(const T of [[0,1,2],[0,1,3]]){
  const h=L.table[a][b].get(T.reduce((s,i)=>s|1<<i,0));
  const r={T,settings:0,attempts:0,partialCharts:0,dead:0,truncated:[],hit:null};
  if(h)for(let x=0;x<20;x++)for(let y=0;y<20;y++)if(h[x]>>y&1){
    const label=20*x+y,z=placeK(L,T,a,b,label,1e7),w=placeDirectK(L,T,a,b,label,1e7);
    assert.deepEqual(z,w);assert(!z.hit&&!z.stopped);r.settings++;
    r.attempts+=z.stats.attempts;r.partialCharts+=z.stats.partialCharts;r.dead+=z.stats.dead;
  }
  rows.push(r);
 }
 assert.deepEqual({j,a,b,rows},expected.runs[j]);console.log(JSON.stringify({j,a,b,rows}));
}
