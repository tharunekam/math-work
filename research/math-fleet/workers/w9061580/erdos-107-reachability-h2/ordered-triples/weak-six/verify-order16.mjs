import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {weakCount,weakWords} from './formula.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const words=weakWords(16),by=new Map;
function adjacent(table){
 let k=0,word=0;
 for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++,k++)
  if(b===a+1&&c===a+2&&table[k]==='1')word|=1<<a;
 return word;
}
for(const name of ['order16-0000-0534.json','order16-0534-1068.json','order16-1068-1602.json']){
 for(const [w,t] of read(name)){
  assert(!by.has(w));assert.equal(t.length,560);assert.equal(adjacent(t),w);
  assert.deepEqual(weakCount(16,t),[0,0,0,0,0]);by.set(w,t);
 }
}
assert.deepEqual([...by.keys()].sort((x,y)=>x-y),words.reps);
assert.deepEqual([words.all.length,words.reps.length,by.size],[6272,1602,1602]);
console.log('All 6,272 locally admissible adjacent words occur at order 16.');
