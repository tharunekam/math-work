import fs from 'node:fs';
import assert from 'node:assert/strict';
import {sectionCapacity} from './section-capacity.mjs';

const load = name => JSON.parse(fs.readFileSync(new URL(name,import.meta.url)));
const inputs = load('./section-capacity-cases.json');
const target = load('./integer-axis-sections.json');
const invariants = load('./profile-certificates.json');
const data=[], controls=[];
for(const [j,cert] of target.entries()) {
  const z=invariants.profiles[j], result={id:cert.id};
  assert.equal(cert.id,z.id);
  for(const [axis,lengths] of [['horizontal',z.widths],['vertical',z.heights]]) {
    const rows=cert[axis].sections.map(row=>row.map(k=>[k,lengths[z.labels.indexOf(k)]]));
    result[axis]=sectionCapacity(z.labels,134,rows);
    assert(result[axis].firstFailure);
  }
  data.push(result);
}

for(const z of inputs.positiveControls) {
  const labels=z.tiles.map(t=>t[0]).sort((a,b)=>a-b);
  const mask=labels.reduce((s,k)=>s|(1n<<BigInt(k-1)),0n);
  assert.equal(mask.toString(16),z.mask);
  assert.equal(new Set(labels).size,z.tiles.length);
  const cells=new Uint8Array(58*58);
  for(const [k,x,y,w,h] of z.tiles) {
    assert.equal(Math.min(w,h),k);assert.equal(Math.max(w,h),k+1);
    assert(x>=0&&y>=0&&x+w<=58&&y+h<=58);
    for(let i=x;i<x+w;i++)for(let j=y;j<y+h;j++)cells[58*j+i]++;
  }
  assert(cells.every(v=>v===1));
  const result={id:z.mask};
  for(const [axis,at,along,across] of [['horizontal',2,3,4],['vertical',1,4,3]]) {
    const slices=Array.from({length:58},(_,i)=>z.tiles.filter(t=>t[at]<=i&&i<t[at]+t[across]).map(t=>[t[0],t[along]]));
    result[axis]=sectionCapacity(labels,58,slices);
    assert.equal(result[axis].firstFailure,null);
  }
  controls.push(result);
}
assert.deepEqual({data,controls},inputs.results);
console.log('All 12 synthetic section sequences excluded from just 3–8 observed sections. Both axis sequences of all six physical 58-squares survive.');
