import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../../target-22526/replay-positive-cones.mjs';
const source=JSON.parse(readFileSync(new URL('../../capacity-price-cones/24542-price-forest.json',import.meta.url)));
const G=physicalAdj();verifySeedForest(source,G);assert.equal(source.orbits.length,94);
const B=blocks(source,G);
const signedRows=i=>{
 const I=source.orbits[i]>>12,U=source.orbits[i]&4095;
 return B.owner(I).concat(B.choices(I,1,10).map(([M,r])=>U&M?r:r.map(x=>-x)),B.fail(I,U));
};
if(process.argv[2]==='rows'){
 writeFileSync(1,JSON.stringify({base:B.base,cuts:source.orbits.map((_,i)=>signedRows(i))}));
 process.exit(0);
}
const poly=weightPoly(G,24542);
const start=Number(process.argv[2]??0), stop=Number(process.argv[3]??94);
assert.ok(Number.isInteger(start)&&Number.isInteger(stop)&&start>=0&&start<stop&&stop<=94);
for(let i=start;i<stop;i++){
 if(globalThis.gc)globalThis.gc();
 const cuts=signedRows(i);
 const {vertices}=clipPoly(poly,B.base,cuts,25000);assert.ok(vertices.length>0);
 const sums=vertices.map(v=>v.reduce((a,x)=>a+x,0));
 assert.ok(sums.every(s=>Number.isSafeInteger(s)&&s>0));
 console.log(i,vertices.length,Math.max(...sums));
}
