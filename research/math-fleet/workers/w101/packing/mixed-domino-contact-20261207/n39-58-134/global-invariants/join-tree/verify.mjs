import fs from 'node:fs';
import assert from 'node:assert/strict';
import {joinTree} from './construct.mjs';

const fixtures=JSON.parse(fs.readFileSync(new URL('./controls.json',import.meta.url)));
function replay(rows,labels,widths,heights,side){
  assert.equal(rows.length,side);
  for(const [i,k] of labels.entries())assert.equal(rows.filter(m=>(m>>i)&1).length,heights[i]);
  for(const m of rows)assert.equal(widths.reduce((s,w,i)=>s+(((m>>i)&1)?w:0),0),side);
  const {columns,defect}=joinTree(rows,labels,widths,side);
  assert.equal(defect,0);
  for(const [i,k] of labels.entries())assert.equal(columns.filter(m=>(m>>i)&1).length,widths[i]);
  for(const r of rows)for(const c of columns){const m=r&c;assert(m>0&&!(m&(m-1)));}
}
for(const {tiles} of fixtures.physical58){
  const labels=tiles.map(t=>t[0]).sort((a,b)=>a-b);
  for(const [at,normal,tangent] of [[2,4,3],[1,3,4]]){
    const dimensions=i=>labels.map(k=>tiles.find(t=>t[0]===k)[i]);
    const rows=Array.from({length:58},(_,j)=>tiles.reduce((m,t)=>m|((t[at]<=j&&j<t[at]+t[normal])?1<<labels.indexOf(t[0]):0),0));
    replay(rows,labels,dimensions(tangent),dimensions(normal),58);
  }
}
const b=fixtures.branching15;
replay(b.groups.flatMap(([m,k])=>Array(k).fill(m)),b.labels,b.widths,b.heights,15);
console.log('All 12 physical 58-square projections and the non-interval 15-square branching control have exact coupled completions.');
