import fs from 'node:fs';
import {replaySeed} from '../reader.mjs';
const source=fs.readFileSync(new URL('../antichain/GraphMemoData.lean',import.meta.url),'utf8');
const pop=Array.from({length:64},(_,i)=>i.toString(2).split('1').length-1);
const count=x=>pop[x&63]+pop[(x>>>6)&63]+pop[(x>>>12)&63]+pop[(x>>>18)&63];
const counts=new Uint8Array(1<<21);let total=0;
for(let i=0;i<counts.length;i++){counts[i]=i?counts[i&(i-1)]+1:0;if(counts[i]!==count(i))throw Error('word '+i);total+=counts[i];}
let rows=0,bits=0,degrees=0;
const replay=await replaySeed(source,[0,0],{start(index,board){for(const row of board){if(row>>>board.length||count(row)!==counts[row])throw Error('board '+index);rows++;bits+=board.length;degrees+=count(row);}}},true);
if(rows!==1376507||bits!==27325113||degrees!==3258860||total!==22020096||replay.report.finalOffset!=='76751483715098673')throw Error('physical degree totals differ');
console.log(JSON.stringify({words:counts.length,total,rows,bits,lookups:4*rows,degrees,cursor:replay.report.finalOffset}));
