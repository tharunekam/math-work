import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,renameSync,existsSync,mkdirSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname,join} from 'node:path';
import {deflateSync,inflateSync} from 'node:zlib';

const root=dirname(fileURLToPath(import.meta.url));
const read=name=>readFileSync(join(root,name));
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
const kernel=read('search-complement-upstream.mjs').toString('utf8');
assert.equal(sha(kernel),'e766dd188d63b637155391dcba7c84e2706627852d04f6436a86d9751d749882');
const i=kernel.indexOf('function fieldTables()'),j=kernel.indexOf('const G=fieldTables(),signed=[...L.R]');
assert(i>=0&&j>i);
const {fieldTables,localSingle,verifySingles}=new Function(kernel.slice(i,j)+';return {fieldTables,localSingle,verifySingles};')();
const F=read('physical-1352-saturated.u8'),k=read('classes-1352.u32'),K=new Uint32Array(k.buffer,k.byteOffset,k.length/4);
const mask=read('signed-1559184.bin'),signs=read('known.tsv').toString('ascii').trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
assert.equal(sha(F),'155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9');
assert.equal(sha(k),'76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4');
assert.equal(sha(mask),'e1eec3dfea67472965a0001902cbd9e03f80cdec8a14aa44a6cecd5946d50590');
assert.equal(signs.length,119);
const G=fieldTables(),N=2187;const mark=n=>({f:F.subarray(n*N,(n+1)*N),k:K.subarray(n*N,(n+1)*N)});
const dest=join(root,'single-hulls');mkdirSync(dest,{recursive:true});
const [argLo='0',argHi='3481']=process.argv.slice(2);const a=+argLo,b=+argHi;
assert(Number.isInteger(a)&&Number.isInteger(b)&&a>=0&&a<b&&b<=3481&&a%64===0&&(b%64===0||b===3481));
for(let lo=a;lo<b;lo+=64){
 const hi=Math.min(b,lo+64),p=join(dest,'marks-'+String(lo).padStart(4,'0')+'.json');
 if(existsSync(p)){
  const saved=JSON.parse(readFileSync(p));assert.equal(saved.input_qualified_mask,sha(mask));assert.deepEqual(saved.interval,[lo,hi]);
  const raw=inflateSync(Buffer.from(saved.records_zlib_base64,'base64'));assert.equal(sha(raw),saved.records_sha256);assert.equal(JSON.parse(raw).length,saved.unique);
  continue;
 }
 const by=new Map,scans=[];let occurrences=0;const before=Date.now();
 for(let m=lo;m<hi;m++){
  const {f,k}=mark(m);const r=localSingle(m,f,k,signs,mask,mask,mask,G);
  scans.push([m,r.initial_member_count,r.distinct_eligible_trials,r.excluded.length]);occurrences+=r.excluded.length;
  for(const hit of r.excluded){const previous=by.get(hit.key);if(!previous||hit.steps.length<previous.steps.length)by.set(hit.key,hit);}
 }
 const records=[...by.values()].sort((a,b)=>a.key-b.key),verified=verifySingles({excluded:records},mark,signs);
 const raw=Buffer.from(JSON.stringify(records)+'\n');
 const result={specimen:323,condition:'Native 7#1352, equivalently D393=1865; no Mark-19 alternative is selected.',interval:[lo,hi],input_qualified_mask:sha(mask),input_flags:sha(F),classes_u32le:sha(k),input_geometry:sha(kernel),scans,eligible:scans.reduce((n,r)=>n+r[2],0),occurrences,unique:records.length,verified,records_sha256:sha(raw),records_zlib_base64:deflateSync(raw,{level:9}).toString('base64')};
 writeFileSync(p+'.tmp',JSON.stringify(result)+'\n');renameSync(p+'.tmp',p);
 console.log(JSON.stringify({interval:result.interval,tests:result.eligible,unique:records.length,verified,seconds:(Date.now()-before)/1000}));
}
