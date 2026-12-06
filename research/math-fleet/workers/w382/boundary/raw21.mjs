/** Replay the 21+20 obstruction directly from the 90 physical sites in one corpus shard. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {maskCapacities} from '../census/catalogue_search.mjs';
import {rawSplitScreen,exactCap23} from './raw_split.mjs';
import {lateRows,tailProof,validateTail} from './verify_tail.mjs';

const part=Number(process.argv[2]),out=process.argv[3],step=4096;
const budget=process.argv[4]===undefined?Infinity:Number(process.argv[4]);
assert(Number.isInteger(part)&&part>=0&&part<32&&budget>0);
const root='../census/population21/',read=p=>readFileSync(new URL(p,import.meta.url));
const manifest=JSON.parse(read(root+'manifest.json')),shard=manifest.chunks[Math.floor(part/4)];
const bytes=read(root+shard.name);
assert.equal(createHash('sha256').update(bytes).digest('hex'),shard.sha256);
assert.equal(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),shard.blob);
const length=shard.stop-shard.first,first=Math.floor((part%4)*length/4),end=Math.floor((part%4+1)*length/4);
const stop=Math.min(end,first+budget),words=[];
let previous=shard.prior,cursor=0,gap=0,place=1;
for(const byte of bytes){
  gap+=(byte&127)*place;
  if(byte>=128){place*=128;continue;}
  assert(gap>0);previous+=gap;gap=0;place=1;
  if(cursor>=first&&cursor<stop)words.push(previous);
  cursor++;
}
assert.equal(place,1);assert.equal(previous,shard.last);assert.equal(cursor,length);assert.equal(words.length,stop-first);
const caps=JSON.parse(read('../census/maxima-through-45.json')).caps;
const scan=rawSplitScreen(words,21,20,caps,maskCapacities(20),exactCap23());
const rows=lateRows(),sliceHash=createHash('sha256'),proofHash=createHash('sha256'),field=Buffer.alloc(8);
const put=(hash,n)=>{field.writeBigUInt64LE(BigInt(n));hash.update(field);};
for(const w of words)put(sliceHash,w);
let geometricNodes=0,leaves=0,branches=0,largest=0,residual=0,stats;
mkdirSync(out,{recursive:true});
for(let a=0;a<words.length;a+=step){
  const b=Math.min(a+step,words.length),result=scan(a,b),tape=[];
  for(const [left,q,available,need] of result.kept){
    const forest=tailProof(left,q,available,need,rows);
    validateTail(left,q,available,need,forest,rows);
    const prefix=BigInt(left)|(BigInt(q)<<45n);
    let excluded=0n;
    for(let d=1n;d<=33n;d++)excluded|=(prefix<<d)&(prefix<<(2n*d))&(prefix<<(3n*d));
    assert.equal(available,(2**23-1)^Number((excluded>>67n)&((1n<<23n)-1n)));
    for(const n of [left,q,available,need,forest.length])put(proofHash,n);
    for(const node of forest){
      put(proofHash,node.length);
      for(const n of node)put(proofHash,n);
      if(node[1]===0)leaves++;else branches++;
    }
    geometricNodes+=forest.length;largest=Math.max(largest,forest.length);residual++;
    tape.push(JSON.stringify([left,q,available,need,forest]));
  }
  if(tape.length)writeFileSync(join(out,'terminal-'+String(a+shard.first+first)+'.jsonl'),tape.join('\n')+'\n');
  result.kept.length=0;stats=result.totals;
  console.log(JSON.stringify({part,checked:b,terminal:residual,geometric_nodes:geometricNodes}));
}
assert.equal(residual,stats.exact_capacity_sufficient);
const receipt={head:process.env.GITHUB_SHA,part,source_blob:shard.blob,first:shard.first+first,stop:shard.first+stop,
  completed_shard:stop===end,left_sha256:sliceHash.digest('hex'),filter:stats,terminal_cases:residual,
  certificate_sha256:proofHash.digest('hex'),geometric_nodes:geometricNodes,leaves,branches,largest,
  ordinary_lean_verified:false,exit_status:0};
writeFileSync(join(out,'receipt.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
