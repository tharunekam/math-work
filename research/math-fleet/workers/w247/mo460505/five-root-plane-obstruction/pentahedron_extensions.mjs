// Verify the two 20-point patterns on the ten derived planes.
import assert from 'node:assert/strict';
const V = [0,1,2,3,4];
const E = V.flatMap(i => V.filter(j => j > i).map(j => [i,j]));
const triangles = V.flatMap(i => V.filter(j => j > i).flatMap(j =>
  V.filter(k => k > j).map(k => [i,j,k])));
const match = (r,s) => r.some(x => s.includes(x));
const adjacent = E.flatMap((a,i) => E.flatMap((b,j) =>
  j > i && match(a,b) ? [[i,j]] : []));
assert.equal(adjacent.length,30);
let patterns = 0;
for (let mask=0; mask<1<<triangles.length; mask++) {
  const marked=triangles.filter((_,j) => mask & (1<<j));
  if (V.some(v => ![0,6].includes(marked.filter(t => t.includes(v)).length))) continue;
  const labels=[];
  for(const t of marked) {
    const z=E.flatMap((e,i) => e.every(x=>t.includes(x))?[i]:[]);
    labels.push(z,z);
  }
  for(const i of V) {
    if(marked.some(t=>t.includes(i))) continue;
    for(const j of V.filter(j=>j!==i)) {
      labels.push(E.flatMap((e,k)=>e.includes(i)&&!e.includes(j)?[k]:[]));
    }
  }
  assert.equal(labels.length,20);
  assert(labels.every(s=>s.length===3));
  assert(E.every((_,i)=>labels.filter(s=>s.includes(i)).length===6));
  for(let i=0;i<10;i++)for(let j=0;j<i;j++)
    assert.equal(labels.filter(t=>t.includes(i)&&t.includes(j)).length,
      match(E[i],E[j]) ? 2 : 0);
  console.log(JSON.stringify({markedTriangles:marked.length,newPoints:labels.length,
    totalIncidences:labels.reduce((s,l)=>s+l.length,0)}));
  patterns++;
}
assert.equal(patterns,2);
