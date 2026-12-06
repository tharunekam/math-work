/** Exhaust a disjoint class of the full physical 21-by-20 decision. */
import assert from 'node:assert/strict';
import {existsSync,readFileSync,writeFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {anchoredSearch} from './check_fixed_right_classes.mjs';
const dir=new URL('matrix/anchored-partition/',import.meta.url);
const plan=JSON.parse(readFileSync(new URL('plan.json',dir)));
const group=Number(process.argv[2]);
assert(Number.isInteger(group)&&group>=0&&group<plan.groups);
const first=group*plan.keys_per_group,stop=first+plan.keys_per_group;
const words=Array.from({length:stop-first},()=>[]);
let total=0;
physicalWords(21,w=>{total++;const k=w%4096;if(k>=first&&k<stop)words[k-first].push(w);});
assert.equal(total,plan.physical_words);
const small=exactCap23().subarray(0,2**20);
const ranks=JSON.parse(readFileSync(new URL('../census/maxima-through-45.json',import.meta.url))).caps;
const table=readFileSync(new URL('matrix/long-capacities.tsv',import.meta.url),'utf8');
const long=new Map(table.trim().split('\n').map(l=>l.split('\t').map(Number)));
const result=[];
for(let k=first;k<stop;k++){
  const ws=words[k-first];assert.equal(ws.length,plan.count_at_key[k]);
  if(ws.length)result.push({key:k,...anchoredSearch(ws,20,small,long,ranks)});
}
const name='block-'+String(group).padStart(2,'0')+'.json';
if(existsSync(new URL(name,dir)))assert.deepEqual(result,JSON.parse(readFileSync(new URL(name,dir))));
if(process.argv[3])writeFileSync(process.argv[3],JSON.stringify(result)+'\n');
console.log(JSON.stringify({group,verified_classes:result.length,words:result.reduce((s,r)=>s+r.words,0),states:result.reduce((s,r)=>s+r.nodes,0)}));
