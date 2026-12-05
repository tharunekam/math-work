import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,openSync,writeSync,closeSync} from 'node:fs';
import {join} from 'node:path';
import {directCosetFit} from './physical-coset-fit.mjs';
import {inflateSync} from 'node:zlib';
import {folder,inputData,read,sha,study} from './inputs.mjs';
import {allTemplateTables,throughDirectionGeometry,scanThrough41} from './verify-through-vector-spaces.mjs';
import {indexFragmentPairs,vectorCosetFilter} from '../../../short-domain/vector-coset-equivalences.mjs';

const {spec,nonvector,mask,remaining}=inputData();
const geometry=throughDirectionGeometry(spec,nonvector),templates=allTemplateTables().balanced;
const {n,add,sub,rep}=geometry;
const bad=(d,s)=>{const i=n*d+s;return !!(mask[i>>3]&(1<<(i%8)));};
function ban(d,s){for(const a of [d,rep[add(d,s)],rep[sub(d,s)]]){const i=n*a+s;mask[i>>3]|=1<<(i%8);}}
for(const part of ['second','third']){
 const row=read(study+'/short-domain/general-pairs-'+part+'-forbidden-sums.json');
 const delta=inflateSync(Buffer.from(row.bitmask_zlib_base64,'base64'));
 assert.equal(sha(delta),row.bitmask_sha256);assert.equal(delta.length,mask.length);
 for(let i=0;i<mask.length;i++)mask[i]|=delta[i];
}
for(const t of [409,670,791,1695,1711,1935])ban(41,t);
for(const [d,t] of [[116,445],[140,446],[161,662],[482,1745],[912,645],[949,646]])ban(d,t);
assert.equal(sha(mask),'41d834005d66466e7da9747b7486c3fb0ba11c79da158b101aa3155c423ce25c');
const live=remaining.filter(t=>!bad(41,t));assert.equal(live.length,677);

const start=Number(process.argv[3]||0),stop=Number(process.argv[4]||11011);
assert(Number.isInteger(start)&&Number.isInteger(stop)&&0<=start&&start<stop&&stop<=11011);
if(process.env.W102_EXTRACT_41){
 const out=process.env.W102_EXTRACT_41,fd=openSync(join(out,'candidates.bin'),'w'),batch=new Uint16Array(3*4096);let used=0;
 const dump=()=>{if(used)writeSync(fd,Buffer.from(batch.buffer,0,2*used));used=0;};
 const collect=(i,j,s)=>{batch[used++]=i;batch[used++]=j;batch[used++]=s;if(used===batch.length)dump();};
 let raw;
 try{raw=scanThrough41(geometry,templates,spec,mask,live,start,stop,null,collect);dump();}finally{closeSync(fd);}
 writeFileSync(join(out,'templates.txt'),templates.map(T=>T.join(' ')).join('\n')+'\n');
 writeFileSync(join(out,'spaces.txt'),geometry.spaces.map(v=>v.join(' ')).join('\n')+'\n');
 writeFileSync(join(out,'fragments.txt'),nonvector.map(([_,F],i)=>[i,F.length,...F].join(' ')).join('\n')+'\n');
 writeFileSync(join(out,'baseline.json'),JSON.stringify(raw.counts)+'\n');
 console.log(JSON.stringify({range:[start,stop],signedModels:Object.values(raw.counts).reduce((a,b)=>a+b,0)}));
 process.exit(0);
}
const labels=readFileSync(process.argv[2]);
assert.equal(sha(labels),'af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc');
const groups=new Uint32Array(labels.buffer,labels.byteOffset,labels.byteLength/4);
const pairs=indexFragmentPairs(geometry,nonvector);
const base=scanThrough41(geometry,templates,spec,mask,live,start,stop);
const local867=[],hooks=(h,basis)=>process.env.W102_DIRECT_COSETS?directCosetFit(geometry,basis,pairs,groups):vectorCosetFilter(geometry,basis,pairs,groups).accepts;
const refined=scanThrough41(geometry,templates,spec,mask,live,start,stop,hooks,(ix,i,t)=>{if(t===867)local867.push([ix,i]);});
for(const [s,c]of Object.entries(refined.counts))assert(c<=base.counts[s]);
const doc={scope:[start,stop],snapshot:472456,live_sums:live,baseline:base.counts,
 refined:refined.counts,surviving_signed_models:Object.values(refined.counts).reduce((a,b)=>a+b,0),possible_spaces_by_sum:refined.positive_spaces,first_table:refined.examples,
 chosen_867:local867};
if(process.argv[5])writeFileSync(process.argv[5],JSON.stringify(doc)+'\n');
console.log(JSON.stringify({range:doc.scope,baseline:Object.values(base.counts).reduce((a,b)=>a+b,0),baseline_sums:Object.keys(base.counts).length,refined:doc.surviving_signed_models,refined_sums:Object.keys(refined.counts).length,chosen_867:local867.length}));
