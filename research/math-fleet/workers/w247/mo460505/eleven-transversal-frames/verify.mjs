import assert from 'node:assert/strict';
import fs from 'node:fs';
import {c11Pairs,c11AnyFrames,repairLayerChart,proportionalFrames,allLinearFrames} from './frames.mjs';
function seeds(a,b){return [Array(5).fill(0),a,b].map(xs=>[55,...xs.map((v,r)=>11*r+v)]);}
if(process.argv[2]==='frames'){
 const all=allLinearFrames();assert.equal(all.length,20772);
 for(const {a,b}of all)console.log([...a,...b].join(' '));
} else {
 const cols=c11Pairs(), answer=[];
 for(const [i,base]of proportionalFrames().entries())for(const t of [2,3]){
  const frame=c11AnyFrames(seeds(base.x,base.x.map(v=>t*v%11)));
  const z=repairLayerChart(cols,frame,[],5,1e8);
  assert(!z.stats.stopped);assert(!z.hit);
  answer.push({i,t,base:base.x,...z});
 }
 const expected=JSON.parse(fs.readFileSync(new URL('proportional.json',import.meta.url),'utf8'));
 assert.deepEqual(answer,expected);console.log(JSON.stringify({frames:answer.length,partialConfigurations:answer.reduce((s,z)=>s+z.stats.seeds,0)}));
}
