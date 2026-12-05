import fs from 'node:fs';
import assert from 'node:assert/strict';
import {predictedShapes,triples} from './matchings.mjs';

const atlas=JSON.parse(fs.readFileSync(new URL('canonical-signed-charts.json',import.meta.url),'utf8'));
const physical=atlas.endpointTriplesById,byPoints=new Map(physical.map((r,i)=>[r.join(),i]));
const shadows=new Map(triples.map((r,i)=>[r.join(),i]));
const seen=new Set(),profiles={};
for(const [signature,target] of predictedShapes()) {
  const order=target.pairs.map(r=>r.slice());
  if(target.bit===1 && target.kind==='parity') order[0].reverse();
  if(target.bit===1 && target.kind==='cyclic') [order[1],order[2]]=[order[2],order[1]];
  const translate=order.flat();
  for(let mask=0;mask<64;mask++) {
    const rowMap=physical.map(row=>{
      const t=row.map(p=>2*translate[p>>1]+((p&1)^((mask>>(p>>1))&1))).sort((a,b)=>a-b);
      return byPoints.get(t.join());
    });
    for(const source of atlas.families[target.kind].normalizedSignedCharts) {
      const rows=source.map(i=>rowMap[i]).sort((a,b)=>a-b);
      const pairs=new Set(),weights=Array(20).fill(0);
      for(const id of rows) {
        const r=physical[id];
        const projection=r.map(p=>p>>1);
        weights[shadows.get(projection.join())]++;
        for(let i=0;i<3;i++) for(let j=0;j<i;j++) {
          const k=12*r[j]+r[i];
          assert(!pairs.has(k));pairs.add(k);
        }
      }
      assert.equal(pairs.size,60);
      assert.equal(weights.join(''),signature);
      const s=rows.join('.');
      assert(!seen.has(s));seen.add(s);
    }
  }
  profiles[target.kind]=(profiles[target.kind]||0)+1;
}
assert.equal(seen.size,115200);
console.log(JSON.stringify({distinctReconstructedLabelledPlanes:seen.size,profiles}));
