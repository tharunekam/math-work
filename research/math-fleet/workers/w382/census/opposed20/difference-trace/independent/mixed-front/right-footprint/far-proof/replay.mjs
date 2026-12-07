import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {capacities20,farForests,verifyFarForest} from './physical.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const hash=b=>createHash('sha256').update(b).digest('hex');
const manifest=JSON.parse(read('manifest.json')),cap=capacities20();
for(const goal of manifest.goals){
 const raw=Buffer.from(read('../cores-'+goal.need+'.b64'),'base64'),cores=[];
 for(let i=0;i<raw.length;){const c=raw.readUIntLE(i,3);i+=3;const erasures=[];
  for(let x=c;x;x&=x-1){erasures.push(raw.readUIntLE(i,3));i+=3;}cores.push([c,...erasures]);}
 const body=Buffer.concat(goal.pages.map(p=>{const b=Buffer.from(read(p.file),'base64');
  assert.equal(b.length,p.bytes);assert.equal(hash(b),p.sha256);return b;}));
 assert.equal(hash(body),goal.sha256);
 assert.deepEqual(verifyFarForest(cores,goal.need,body,manifest.partitions,cap),goal.independent);
 const rebuilt=farForests(cores,goal.need,cap);assert.deepEqual(Buffer.from(rebuilt.bits,'base64'),body);
 console.log(JSON.stringify(goal.independent));
}
