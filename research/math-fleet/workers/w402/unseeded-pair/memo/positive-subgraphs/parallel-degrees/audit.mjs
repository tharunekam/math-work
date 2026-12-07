import fs from 'node:fs';
import {replaySeed} from '../reader.mjs';
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const source=read('../antichain/GraphMemoData.lean');
const units=BigInt(read('ParallelDegrees.lean').match(/units : Nat := (0x[0-9a-f]+)/)[1]);
const shifts=Array.from({length:21},(_,i)=>BigInt(22*i));
function count(x){let n=0;while(x){x&=x-1;n++;}return n;}
let boards=0,rows=0,probes=0,highVertices=0,cases=0,saturated=0;
const checked=await replaySeed(source,[0,0],{start(index,board){
  boards++;let bits=0n,word=0n,high=0;
  for(let i=0;i<board.length;i++)bits|=BigInt(board[i])<<shifts[i];
  for(let j=0;j<board.length;j++)word+=(bits>>BigInt(j))&units;
  const degrees=board.map((row,v)=>{const degree=Number((word>>shifts[v])&4194303n);if(count(row)!==degree)throw Error('degree '+index);rows++;probes+=board.length;if(degree>=4)high|=1<<v;return degree;});
  highVertices+=count(high);
  for(const minimal of [false,true])for(let v=0;v<board.length;v++){
    const packed=v<2&&degrees[v]>=2||degrees[v]>=3&&!!(board[v]&((minimal?high:0)|3));
    const spec=v<2&&degrees[v]>=2||degrees[v]>=3&&board.some((row,u)=>!!(row&(1<<v))&&(u<2||minimal&&degrees[u]>=4));
    if(packed!==spec)throw Error('saturation '+index+' vertex '+v);cases++;if(packed)saturated++;
  }
}},true);
if(boards!==69806||rows!==1376507||probes!==27325113||saturated!==921554||cases!==2753014||highVertices!==52548||checked.report.finalOffset!=='76751483715098673')throw Error('full physical replay differs');
console.log(JSON.stringify({boards,rows,probes,highVertices,cases,saturated,cursor:checked.report.finalOffset}));
