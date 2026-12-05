import {mkdirSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import assert from 'node:assert/strict';
import {inputData,study,read,sha} from '../nonvector-plane-1/native-pair-census/pencil-41/inputs.mjs';
import {allTemplateTables,throughDirectionGeometry} from '../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';

const out=process.argv[2];
if(!out)throw Error('Usage: node export-inputs.mjs OUTPUT_DIRECTORY');
mkdirSync(out,{recursive:true});
const {spec,nonvector,mask}=inputData(),G=throughDirectionGeometry(spec,nonvector);
const emit=(name,rows)=>writeFileSync(join(out,name),rows.map(r=>r.join(' ')).join('\n')+'\n');
emit('initial.txt',[...G.initial]);emit('nonshort.txt',spec.certified_nonshort.map(d=>[d]));
emit('native.txt',G.nativeSupports);emit('templates.txt',allTemplateTables().balanced);
emit('fragments.txt',nonvector.map(([_,F],i)=>[i,F.length,...F]));
for(const file of ['general-pairs-second-forbidden-sums.json','general-pairs-third-forbidden-sums.json','vector-1297-forbidden-sums.json']){
 const doc=read(study+'/short-domain/'+file),raw=inflateSync(Buffer.from(doc.bitmask_zlib_base64,'base64'));
 assert.equal(sha(raw),doc.bitmask_sha256);assert.equal(raw.length,mask.length);
 for(let i=0;i<mask.length;i++)mask[i]|=raw[i];
}
for(const [d,s]of [...[409,670,791,1695,1711,1935].map(t=>[41,t]),[116,445],[140,446],[161,662],[482,1745],[912,645],[949,646]]){
 for(const a of [d,G.rep[G.add(d,s)],G.rep[G.sub(d,s)]]){const k=2187*a+s;mask[k>>3]|=1<<(k%8);}
}
assert.equal(sha(mask),'233fef2dcfd2c63c433b2076ea4918046c60863fe714756c42f0507f85f89b51');
writeFileSync(join(out,'forbidden.bin'),mask);
const doc=read(study+'/template-bank/joint-independent/global-cap/native-possible-472735.json');
const native=inflateSync(Buffer.from(doc.bitmask_zlib_base64,'base64'));
assert.equal(sha(native),'2a41a3efaa8fdbab8c9c1c14b73fdda775c1ef58a3068b1e677cc140ad9b6563');
writeFileSync(join(out,'native-possible.bin'),native);
console.log(JSON.stringify({templateCount:3744,nonvectorFragments:nonvector.length,signedInputSha:sha(mask),nativeInputSha:sha(native)}));
