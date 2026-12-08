import assert from 'node:assert/strict';
import {count,cosets,neighbors,projection} from './clebsch-digits.mjs';

function fourNeighborStars(T) {
  const stars=[];
  for (let q=T; q; q&=q-1) {
    const i=31-Math.clz32(q&-q), missing=[];
    for (const bank of neighbors) {
      const degree=count[bank[i]&T];
      if (degree>4) return null;
      if (degree===4) {
        const absent=bank[i]&~T;
        missing.push(i^(31-Math.clz32(absent)));
      }
    }
    stars.push({i,missing});
  }
  return stars;
}

function equalCenterGroups(T,stars) {
  const vertices=stars.map(x=>x.i);
  const edges=[], saturated=new Set();
  for (const x of stars) for (const y of stars) {
    if (x.i>=y.i) continue;
    const d=x.i^y.i, bank=cosets.findIndex(H=>H.includes(d));
    const p=projection(d,x.axis), q=projection(d,y.axis);
    const independent=p!==0 && q!==0 && p!==q;
    if (independent) saturated.add(bank);
    edges.push({i:x.i,j:y.i,bank,p,q,independent});
  }
  const sets=vertices.map(i=>new Set([i]));
  for (const e of edges) {
    if (e.p!==e.q || !saturated.has(e.bank)) continue;
    const first=sets.find(c=>c.has(e.i)),second=sets.find(c=>c.has(e.j));
    if (first===second) continue;
    for (const vertex of second) first.add(vertex);
    sets.splice(sets.indexOf(second),1);
  }
  assert.deepEqual(sets.map(c=>c.size).sort(),[5,5]);
  assert.equal(saturated.size,2);
  for (const bank of saturated) {
    const incident=new Set();
    for (const e of edges.filter(e=>e.bank===bank && e.independent)) {
      assert.notEqual(sets.find(c=>c.has(e.i)),sets.find(c=>c.has(e.j)));
      incident.add(e.i); incident.add(e.j);
    }
    assert.equal(incident.size,10);
  }
  return {T,axes:stars.map(s=>[s.i,s.axis]),groups:sets.map(s=>[...s].sort((a,b)=>a-b)),
    saturated:[...saturated].sort()};
}

const histogram={},remaining=[];
for (let T=1; T<65536; ++T) {
  const stars=fourNeighborStars(T);
  if (!stars) continue;
  const t=count[T];
  histogram[t]=(histogram[t]??0)+1;
  if (t!==10) continue;
  assert.ok(stars.some(x=>x.missing.length>0));
  let compatible=true;
  for (const star of stars) {
    const choices=cosets[0].filter(u=>star.missing.every(d=>projection(d,u)===0));
    if (!choices.length) {compatible=false; break;}
    star.choices=choices;
  }
  if (!compatible) continue;
  for (const star of stars) {assert.equal(star.choices.length,1); star.axis=star.choices[0];}
  remaining.push(equalCenterGroups(T,stars));
}
assert.deepEqual(histogram,{1:16,2:120,3:560,4:1820,5:4368,6:7960,7:10960,8:10710,9:6000,10:528});
assert.equal(remaining.length,48);
console.log(JSON.stringify({histogram,remaining},null,2));
