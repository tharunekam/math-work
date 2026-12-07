import assert from 'node:assert/strict';
import {readFileSync,readdirSync,writeFileSync,renameSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {physicalAdj,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {verifyPhysicalRoot} from './verified-physical-root.mjs';
const [target,folder]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p,'utf8'));
const t=read(target),F=read(new URL('price-forest.json',import.meta.url)),A=physicalAdj(),P=weightPoly(A,24543);
assert.equal(8192*t.I+t.U,F.orbits[t.index]);verifySeedForest(F,A);
const installed=[];
for(const name of readdirSync(folder).filter(n=>n.startsWith('bisected-')&&n.endsWith('.json'))){
 const block=read(join(folder,name));if(block.index!==t.index||block.pending||!block.solved)continue;
 let slot=t;
 for(const row of block.path){const c=slot.children.find(v=>v.row===row);assert.ok(c);slot=c.tree;}
 if(!slot.pending){assert.deepEqual(slot,block.tree);continue;}
 assert.equal(slot.pending,true);
 const leafCount=(n)=>n.terms?1:leafCount(n.left)+leafCount(n.right);
 assert.equal(leafCount(block.tree),block.solved);
 for(const field of ['pending','n'])delete slot[field];Object.assign(slot,block.tree);installed.push(block.path);
}
if(!installed.length){console.log('No new complete edge partitions');process.exit(0);}
const receipt=verifyPhysicalRoot(t,P,F,A,{allowPending:true});
for(const [p,z] of [[target,t],[join(dirname(target),'receipt-'+t.index+'.json'),receipt]]){
 writeFileSync(p+'.tmp',JSON.stringify(z)+'\n');renameSync(p+'.tmp',p);
}
console.log(JSON.stringify({installed,receipt}));
