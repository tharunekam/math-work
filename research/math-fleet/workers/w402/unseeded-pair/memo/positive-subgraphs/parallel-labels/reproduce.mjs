import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {originalImages} from '../packed-images/original-images.mjs';
import {encodeFast} from '../packed-images/encode.mjs';
import {replayFast} from '../packed-images/reader.mjs';
import {measureBundles} from './bundle-effort.mjs';
import {checkDegreeLabels} from './degree-label-replay.mjs';
import {validateLimbReads} from './limb-replay.mjs';
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const hash=x=>createHash('sha256').update(x).digest('hex');
const expected=JSON.parse(read('../packed-images/checked.json'));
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
const result=JSON.parse(read('./checked.json'));
const physicalLabels=checkDegreeLabels(encoded.bytes,1063,encoded);
const edgeFields=validateLimbReads(encoded);
if(JSON.stringify(physicalLabels)!==JSON.stringify(result.physical)||JSON.stringify(edgeFields)!==JSON.stringify(result.cross_word))throw Error('physical degree replay');
const bundle=measureBundles(encoded.bytes,1063,encoded);
if(JSON.stringify(bundle)!==JSON.stringify(JSON.parse(read('./bundle-effort.json'))))throw Error('attachment enumeration');
const pure = s => s.replace(/^import [^\n]*\n/gm,'').replace(/#print axioms[^\n]*\n/g,'').trim()+'\n';
const priorSource=read('../packed-images/candidate.lean'), anchor='namespace W402.BlockMemo\nopen W402.GrowthProgram W402.MemoProof';
if(hash(priorSource)!==result.prior_sha256)throw Error('prior theorem SHA');
const degree=read('../parallel-degrees/ParallelDegrees.lean');
if(hash(degree)!==result.parallel_degree_sha256)throw Error('parallel degree SHA');
const proof=priorSource.replace(anchor,pure(degree)+'\n'+pure(read('./PackedDegreeFlags.lean'))+'\n'+pure(read('./ParallelLabels.lean'))+'\n'+anchor)
  .replace('some (.split (guardedChildren true board pivot long))','some (.split (ParallelLabels.children true board pivot long))')
  .replace('  | expand pivot long =>\n    simp only [action] at checked','  | expand pivot long =>\n    simp only [action, ParallelLabels.children_eq] at checked');
if(proof!==read('./candidate.lean')||Buffer.byteLength(proof)!==result.bytes||hash(proof)!==result.candidate_sha256)throw Error('final registered proof');
console.log(JSON.stringify({sha256:hash(proof),bytes:Buffer.byteLength(proof),physicalLabels,edgeFields},null,2));
