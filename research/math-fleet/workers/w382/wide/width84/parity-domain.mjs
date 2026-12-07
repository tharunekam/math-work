import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

function streamParity42(minimum,emit){
  const half=21,full=(1<<half)-1,hist={},triples=Array.from({length:half},()=>[]),cross=[];
  const pop=w=>{let k=0;while(w){w&=w-1;k++}return k};
  for(let j=0;j<half;j++)for(let d=1;3*d<=j;d++)triples[j].push((1<<(j-d))|(1<<(j-2*d))|(1<<(j-3*d)));
  for(let d=1;3*d<42;d+=2)for(let a=0;a+3*d<42;a++){
    let even=0,odd=0;for(let j=0;j<4;j++){let p=a+j*d;if(p&1)odd|=1<<(p>>1);else even|=1<<(p>>1)}
    cross.push([even,odd]);
  }
  let nodes=0,roots=0,ordered=0,emitted=0;
  function physical(e,o){let word=0;for(let i=0;i<half;i++){word+=(e>>i&1)*2**(2*i)+(o>>i&1)*2**(2*i+1)}return word}
  function record(e,o,p){const w=physical(e,o);ordered++;emit(w,p);hist[p]=(hist[p]??0)+1;emitted++;if(pop(o)>=Math.ceil(minimum/2))return;let r=0;for(let i=0;i<42;i++)r=r*2+Math.floor(w/2**i)%2;emit(r,p);hist[p]++;emitted++}
  for(let even=0;even<=full;even++){
    let count=pop(even);if(count<Math.ceil(minimum/2))continue;
    let safe=true;for(let d=1;3*d<half;d++)if(even&even>>>d&even>>>(2*d)&even>>>(3*d)){safe=false;break}
    if(!safe)continue;roots++;
    const forbid=new Uint32Array(half);
    for(const [e,o]of cross)if((e&even)===e){const lo=o&-o,hi=o^lo;forbid[31-Math.clz32(lo)]|=hi;forbid[31-Math.clz32(hi)]|=lo}
    function visit(mask,open,qty){
      nodes++;if(qty+pop(open)+count<minimum)return;
      if(!open){record(even,mask,count+qty);return}
      let bit=open&-open,j=31-Math.clz32(bit),rest=open^bit;
      visit(mask,rest,qty);
      if(!triples[j].some(t=>(mask&t)===t))visit(mask|bit,rest&~forbid[j],qty+1);
    }
    visit(0,full,0);
  }
  return {roots,cross_progressions:cross.length,nodes,ordered,emitted,populations:hist};
}
const result=JSON.parse(readFileSync(new URL('sharp.json',import.meta.url),'utf8'));
const words=new Float64Array(result.domain_size);
let seen=0;
const stats=streamParity42(20,w=>{assert.ok(seen<words.length);words[seen++]=w});
assert.equal(seen,words.length);
words.sort();
const data=Buffer.alloc(8*words.length);
for(let i=0;i<words.length;i++){
  if(i)assert.ok(words[i]>words[i-1]);
  data.writeBigUInt64LE(BigInt(words[i]),8*i);
}
assert.equal(createHash('sha256').update(data).digest('hex'),result.domain_sha256);
assert.equal(stats.nodes,result.independent_parity_nodes);
assert.deepEqual(stats.populations,result.half_populations);
console.log(JSON.stringify(stats));
