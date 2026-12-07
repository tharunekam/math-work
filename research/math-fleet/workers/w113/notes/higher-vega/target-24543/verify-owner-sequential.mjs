import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {physicalAdj,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {verifyPhysicalRoot} from './verified-physical-root.mjs';

const read=url=>JSON.parse(readFileSync(new URL(url,import.meta.url)));
const [ownerArg,dir='checkpoints',indexArg]=process.argv.slice(2);
const owner=Number(ownerArg),seed=read('price-forest.json'),adj=physicalAdj();
if(indexArg!==undefined){
 const index=Number(indexArg),tree=read(dir+'/root-'+index+'.json');
 assert.deepEqual([tree.index,tree.I,tree.U],[index,owner,seed.orbits[index]%8192]);
 assert.equal(tree.I,seed.orbits[index]>>13);
 const receipt=verifyPhysicalRoot(tree,weightPoly(adj,24543),seed,adj);
 assert.deepEqual(receipt,read(dir+'/receipt-'+index+'.json'));
 assert.ok(!receipt.pending);
 console.log(JSON.stringify({index,...receipt}));
}else{
 const roots=verifySeedForest(seed,adj).residuals;
 const indices=roots.flatMap((r,i)=>r.I===owner?[i]:[]);
 assert.ok(indices.length>0);
 const checks=[];
 for(const i of indices){
  const run=spawnSync(process.execPath,['--max-old-space-size=160','--max-semi-space-size=4','--optimize-for-size',fileURLToPath(import.meta.url),ownerArg,dir,String(i)],{encoding:'utf8'});
  assert.equal(run.status,0,JSON.stringify({index:i,signal:run.signal,stderr:run.stderr}));
  const result=JSON.parse(run.stdout);checks.push(result);
  process.stderr.write(JSON.stringify(result)+'\n');
 }
 const totals={};
 for(const k of ['representatives','physicalCones','leaves','splits','rays','controls','terms','pulls','pyramids','edgeBisections'])
  totals[k]=checks.reduce((s,r)=>s+(r[k]||0),0);
 totals.largest=Math.max(...checks.map(r=>r.largest));
 console.log(JSON.stringify({toolchain:process.version,mask:24543,owner,indices,totals}));
}
