import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const raw=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex'),'1355aa942d85e62d212a9aed2bad4cf1b28b5d54');
const source=raw.toString('utf8');
function transitions(name){const m=source.match(new RegExp('def '+name+' : List Nat := (\\[[^\\]]*\\])'));return JSON.parse(m[1]);}
const five=[transitions('minDfa35Next0'),transitions('minDfa35Next1')];
const six=JSON.parse(fs.readFileSync(new URL('weighted-transducer.json',import.meta.url),'utf8')).rows;
const queue=[['',0,0]],seen=new Set(['0,0']);let productive=0,strict;
for(let i=0;i<queue.length;i++){const [prefix,a,b]=queue[i];if(b<35){assert(a<120);productive++;}for(let k=0;k<=1;k++){const aa=six[a][k+1],bb=b===35?35:five[k][b];const w=prefix+k,key=[aa,bb].join(',');if(aa<120&&bb===35&&strict===undefined)strict=w;if(!seen.has(key)){seen.add(key);queue.push([w,aa,bb]);}}}
assert.deepEqual([seen.size,productive,strict],[437,316,'0000000000100']);
console.log(JSON.stringify({reachable:seen.size,jointly_productive:productive,shortest_strict_witness:strict}));
