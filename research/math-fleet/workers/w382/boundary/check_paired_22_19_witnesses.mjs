/** Validate an emitted 22-by-19 witness file using only the four physical positions. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const prefix=Number(process.argv[2]);
assert(Number.isInteger(prefix) && prefix>=0 && prefix<64);
const rows=JSON.parse(readFileSync(new URL('paired-22-19/block-'+String(prefix>>>3).padStart(2,'0')+'.json',import.meta.url)));
const receipt=rows[prefix%8];
assert.equal(receipt.prefix,prefix);
const raw=readFileSync(process.argv[3]);
assert.equal(createHash('sha256').update(raw).digest('hex'),receipt.sha256);
let lastLeft=-1,lastRight=-1,count=0;
for(const line of raw.toString('ascii').split('\n')){
  if(!line)continue;
  const [left,right,start,step]=line.split(' ').map(Number);
  assert(Number.isSafeInteger(left) && left>=0 && left<2**45);
  assert(Number.isSafeInteger(right) && right>=0 && right<2**45);
  assert(left>lastLeft || (left===lastLeft && right>lastRight));
  lastLeft=left;lastRight=right;
  let inward=0;
  for(let i=0;i<6;i++)inward+=(Math.floor(right/2**(44-i))%2)*2**i;
  assert.equal(inward,prefix);
  assert(start>=0 && step>0 && start+step<45 && start+2*step>=45 && start+3*step<90);
  for(let i=0;i<4;i++){
    const point=start+i*step;
    const bit=point<45 ? Math.floor(left/2**point)%2 : Math.floor(right/2**(89-point))%2;
    assert.equal(bit,1);
  }
  count++;
}
assert.equal(count,receipt.pairs);
console.log(JSON.stringify({prefix,pairs:count,sha256:receipt.sha256}));
