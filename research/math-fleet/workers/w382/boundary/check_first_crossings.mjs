import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {numericTriple} from './prefix_maxima.mjs';

const read = path=>readFileSync(new URL(path,import.meta.url),'utf8');
const exceptions=read('exception22.txt').trim().split(/\s+/).map(Number);
const matrix=JSON.parse(read('exception-matrix.json')), expected=JSON.parse(read('first-crossing.json'));
const reverse=w=>{let r=0;for(let i=0;i<45;i++){r=r*2+w%2;w=Math.floor(w/2);}return r;};
const triple=numericTriple(), sums=[0,0,0,0], bytes=Buffer.alloc(exceptions.length**2);
let at=0;
for(const a of exceptions)for(const b of exceptions){
  const first=Number((triple(a)&(reverse(b)%2**22))!==0);
  const second=Number((triple(b)&(reverse(a)%2**22))!==0);
  const v=first+2*second; bytes[at++]=v;sums[v]++;
}
assert.deepEqual(sums,[matrix.neither,matrix.onlyFirst,matrix.onlySecond,matrix.both]);
assert.equal(createHash('sha256').update(bytes).digest('hex'),matrix.boolean_matrix_sha256);
const hist=Array(90).fill(0),residual=[],hash=createHash('sha256');
const buf=Buffer.alloc(32);
for(const line of read('witness22.tsv').trim().split('\n').slice(1)){
  const [l,r]=line.split('\t').map(Number),w=BigInt(l)|(BigInt(r)<<45n);
  let end=90,start=-1,step=-1;
  for(let a=0;a<45;a++)for(let d=1;a+3*d<90;d++){
    const z=a+3*d;if(z<45||z>=end)continue;
    const s=BigInt(d),row=(1n|(1n<<s)|(1n<<(2n*s))|(1n<<(3n*s)))<<BigInt(a);
    if((w&row)===row){end=z;start=a;step=d;}
  }
  assert(start>=0);hist[end]++;
  for(const [i,n] of [l,r,start,step].entries())buf.writeBigUInt64LE(BigInt(n),8*i);
  hash.update(buf);
  if(end>=67)residual.push([l,r,start,step,end]);
}
assert.deepEqual(hist,expected.first_ending_distribution);
assert.deepEqual(residual,expected.residual);
assert.equal(hash.digest('hex'),expected.earliest_witness_sha256);
console.log(JSON.stringify({matrix:sums,earliest:hist,last_required_end:hist.findLastIndex(x=>x>0)}));
