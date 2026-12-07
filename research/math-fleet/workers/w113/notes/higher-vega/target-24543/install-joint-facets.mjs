import assert from 'node:assert/strict';
import {readFileSync,readdirSync,writeFileSync,renameSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {physicalAdj,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {verifyHardPricePacket} from '../target-24542/verify_price_checkpoint.mjs';
const [rootFile,proofDir]=process.argv.slice(2);
const read=p=>JSON.parse(readFileSync(p,'utf8')), save=(p,data)=>{writeFileSync(p+'.tmp',JSON.stringify(data)+'\n');renameSync(p+'.tmp',p);};
const root=read(rootFile),seed=read(new URL('price-forest.json',import.meta.url)), A=physicalAdj(),P=weightPoly(A,24543);
assert.equal(8192*root.I+root.U,seed.orbits[root.index]);verifySeedForest(seed,A);
const changed=[];
for(const name of readdirSync(proofDir).filter(s=>/^native-(\d+-)+leaf\.json$/.test(s))){
 const path=name.slice('native-'.length,-'-leaf.json'.length).split('-').map(Number);
 let slot=root;for(const row of path){const child=slot.children.find(c=>c.row===row);assert.ok(child);slot=child.tree;}
 const candidate=read(join(proofDir,name));
 if(!slot.pending){assert.deepEqual(slot,candidate);continue;}
 assert.equal(slot.n,candidate.n);assert.ok(candidate.terms.every(t=>t.kind==='physical'));
 delete slot.pending;Object.assign(slot,candidate);changed.push(path);
}
if(!changed.length){console.log('No new physical records');process.exit(0);}
const receipt=verifyHardPricePacket({mask:24543,allowPending:true,cores:[root]},P,seed,A);
save(rootFile,root);save(join(dirname(rootFile),'receipt-'+root.index+'.json'),receipt);
console.log(JSON.stringify({changed,receipt}));
