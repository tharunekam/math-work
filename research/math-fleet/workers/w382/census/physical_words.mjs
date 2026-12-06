/** Stream sorted physical 45-site masks and check their content-addressed input. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const read=path=>readFileSync(new URL(path,import.meta.url));
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');

export function physicalWords(population,visit){
  if(population===22){
    const bytes=read('population22.u64le');
    assert.equal(sha(bytes),'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0');
    assert.equal(bytes.length,265779*8);
    for(let i=0;i<bytes.length;i+=8)visit(Number(bytes.readBigUInt64LE(i)));
    return;
  }
  assert.equal(population,21);
  const plan=JSON.parse(read('population21/manifest.json')),hash=createHash('sha256'),field=Buffer.alloc(8);
  let word=0,count=0;
  for(const chunk of plan.chunks){
    const bytes=read('population21/'+chunk.name);
    assert.equal(sha(bytes),chunk.sha256);
    assert.equal(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),chunk.blob);
    assert.equal(chunk.first,count);assert.equal(chunk.prior,word);
    let gap=0,unit=1;
    for(const byte of bytes){
      gap+=(byte&127)*unit;
      if(byte>=128){unit*=128;continue;}
      assert(gap>0 && (unit===1 || byte!==0));word+=gap;gap=0;unit=1;count++;
      field.writeBigUInt64LE(BigInt(word));hash.update(field);visit(word);
    }
    assert.equal(unit,1);assert.equal(word,chunk.last);assert.equal(count,chunk.stop);
  }
  assert.equal(count,8281508);assert.equal(hash.digest('hex'),plan.unpacked_uint64_le_sha256);
}
