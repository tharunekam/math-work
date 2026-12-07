import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {originalImages} from './original-images.mjs';
import {encodeFast} from './encode.mjs';
import {replayFast} from './reader.mjs';
import {literals,assembleUnits,indexDeclarations,collectSlice} from '../block-certificate/assembly.mjs';
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const hash=x=>createHash('sha256').update(x).digest('hex');
const expected=JSON.parse(read('./checked.json'));
const old=Object.fromEntries(['instructions','units','roots','retained'].map(k=>[k,Array.from(Buffer.from(read('../block-certificate/'+k+'.hex').trim(),'hex'))]));
const index=[];
function header(i){let h=0;for(let j=5;j>=0;j--)h=h*256+old.units[6*i+j];return {begin:h%131072,position:Math.floor(h/2147483648)};}
for(let i=0;i<1063;i++){const a=header(i),b=header(i+1);index.push({id:i,begin:a.begin,length:b.begin-a.begin,position:a.position,nodes:b.position-a.position});}
const images=[];
originalImages(old,1063,(s,n,rank,image)=>{
  let mask=0n;
  for(let i=0;i<s;i++)mask|=BigInt(i^image[i])<<BigInt(5*i);
  images.push([s,n,rank.toString(16),mask.toString(16)]);
});
const encoded=encodeFast(old,index,images);
for(const [key,v] of Object.entries(encoded.bytes)){
  const section=expected.binary[key];
  if(v.length!==section.bytes||hash(Buffer.from(v).toString('hex')+'\n')!==section.hex_sha256)throw Error('certificate bytes '+key);
}
if(encoded.tagLookup!==expected.tag_lookup_hex||encoded.masks!==expected.distinct_image_masks)throw Error('dictionary metadata');
const physical=replayFast(encoded.bytes,1063,encoded);
if(JSON.stringify(physical)!==JSON.stringify(expected.physically_rechecked))throw Error('physical replay');
const nums=literals(encoded.bytes,index);
nums.data=nums.data.replace('⟨instructions, units, roots, retained⟩','⟨instructions, units, roots, retained, tags, entries, first, middle, last⟩');
const final=assembleUnits(read('../antichain/candidate.lean'),[read('../block-certificate/BlockMemo.lean'),read('./BlockData.lean'),read('./BlockWorld.lean')],nums,indexDeclarations,collectSlice).source;
if(final!==read('./candidate.lean')||hash(final)!==expected.source_sha256||Buffer.byteLength(final)!==expected.source_bytes)throw Error('exact registered source');
console.log(JSON.stringify({source:hash(final),bytes:Buffer.byteLength(final),...physical},null,2));
