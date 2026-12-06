import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const hash=bytes=>createHash('sha256').update(bytes).digest('hex');

export function applyOrderedPhysicalDelta(flags,base64,mode) {
 const counts=[0,0,0];let id=-1,n=0,shift=1;
 for(const byte of Buffer.from(base64,'base64')){
  n+=(byte&127)*shift;if(byte&128){shift*=128;continue;}
  const sign=mode==='outside'?2:1+n%2;id+=1+(mode==='outside'?n:Math.floor(n/2));
  assert.ok(id>=0&&id<flags.length);assert.equal(flags[id],0);flags[id]=sign;counts[sign]++;n=0;shift=1;
 }
 assert.equal(shift,1);return counts;
}

export function physicalSignedCase(k,i){
 const size=2187,flags=new Uint8Array(size*3481),primary=read('../../primary-'+k+'-physical-delta.json'),
 extra=read('./primary-'+k+'-physical.json').result,tag=String(i).padStart(3,'0'),dir='./fixed-binary-'+k+'/',
 record=read(dir+'physical-'+tag+'.json'),caseData=read(dir+'case-'+tag+'.json');
 for(const start of [0,1150,2300,3450]){
  const shard=read('../../../bare-physical-flags-'+start+'.json'),data=inflateSync(Buffer.from(shard.flags_zlib_base64,'base64'));
  assert.equal(hash(data),shard.sha256);flags.set(data,start*size);
 }
 assert.equal(hash(flags),primary.bare_shard_aggregate_sha256);
 const overlay=read('../../../../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json');
 for(const id of overlay.new_exterior_indices){assert.notEqual(flags[id],1);flags[id]=2;}
 applyOrderedPhysicalDelta(flags,primary.delta_base64,'both');assert.equal(hash(flags),primary.flags_sha256);
 applyOrderedPhysicalDelta(flags,extra.ordered_new_exteriors_base64,'outside');assert.equal(hash(flags),extra.full_flags_sha256);
 assert.equal(hash(flags),record.initial_flags_sha256);
 const n=applyOrderedPhysicalDelta(flags,record.physical_delta_base64,'both');assert.deepEqual(n.slice(1),[record.additional_inside,record.additional_outside]);
 assert.equal(hash(flags),record.final_flags_sha256);assert.equal(hash(flags),caseData.result.waves.at(-1).flags);
 assert.equal(record.final_classes_sha256,caseData.result.waves.at(-1).classes);return flags;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [k,i]=process.argv.slice(2).map(Number);if(![1660,1664].includes(k)||!Number.isInteger(i))throw Error('Usage: node verify-physical-delta.mjs PRIMARY CASE');
 console.log(JSON.stringify({primary:k,case:i,flags:hash(physicalSignedCase(k,i))}));
}
