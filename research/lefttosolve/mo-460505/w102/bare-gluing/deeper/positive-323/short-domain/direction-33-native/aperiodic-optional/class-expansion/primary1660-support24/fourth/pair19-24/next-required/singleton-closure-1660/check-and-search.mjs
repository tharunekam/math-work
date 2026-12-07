import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { prepareRoot } from '../../../../verify.mjs';

const here=path.dirname(fileURLToPath(import.meta.url));
const root='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const sha256=data=>createHash('sha256').update(data).digest('hex');
const read=f=>JSON.parse(readFileSync(f,'utf8'));
const input=read(path.join(here,'input-signed.json'));
const initialMask=Uint8Array.from(Buffer.from(input.raw_base64,'base64'));
assert.equal(initialMask.length,597872);
assert.equal(sha256(initialMask),'ace9e7cb42984bfdab18c705ba5259607295acb9a7a98a906de581d185a4de31');
const raw=readFileSync(input.search_source,'utf8');
const arithmetic=raw.slice(raw.indexOf('const N=2187'),raw.indexOf('function original(sample)'));
const method=raw.slice(raw.indexOf('function makeHullSearch'),raw.indexOf('const [firstText')).trim();
assert.equal(sha256(arithmetic),'07179c9226b2a5a21e1e8a8e2d0de25513aa54d91cb721b0f04ab486de2fe6f9');
assert.equal(sha256(method),'a4f0f30c73fe08d8ace6eedb06c22ac2dabee9e244f5f042c1f54de1ff2da41b');
const search=new Function('sha256','b64out',arithmetic+'\n'+method+'\nreturn makeHullSearch;')(
  sha256,b=>Buffer.from(b).toString('base64'));

function validate(kit,f,row,record) {const {F,initial}=kit,{N,code,D,rep,sub,add,arms}=F.G;const b=Uint8Array.from(Buffer.from(record.proof_data,'base64'));if(F.codec.sha256(b)!==record.proof_sha256||F.codec.sha256(row)!==record.initial_sha256)throw Error('changed proof or geometry');let p=0,steps=0,ex=0,cap=0,h=0;function read(){let x=0,m=1;for(let j=0;j<5;j++){if(p>=b.length)throw Error('truncated');const v=b[p++];x+=(v&127)*m;if(v<128)return x;m*=128}throw Error('oversized integer')}const keys=[];while(p<b.length){const delta=read();if(!delta)throw Error('unordered families');h+=delta;const d=h/N|0,t=h%N;if(code(d,t)!==h||t===d||t===F.G.opp[d])throw Error('bad family');const signs=new Map(initial);for(const a of arms(d,t)){if(signs.has(a)&&signs.get(a)!==t||F.is(a*N+t))throw Error('initial conflict');signs.set(a,t)}const kind=read(),n=read(),members=new Set;for(let i=0;i<n;i++){const x=read();if(row[x]!==1||members.has(x))throw Error('unconfirmed seed');members.add(x)}const njoins=read();for(let j=0;j<njoins;j++){const x=read(),y=read(),z=read(),s=add(x,add(y,z));if(x===y||!members.has(x)||!members.has(y)||members.has(z)||[rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)]].some(v=>signs.get(v)!==s))throw Error('invalid physical join on '+f+':'+h);members.add(z);steps++}if(kind===1){const z=read();if(!members.has(z)||row[z]!==2)throw Error('not exterior');ex++}else if(kind===2){if(members.size<28)throw Error('within capacity');cap++}else throw Error('unknown leaf');keys.push(h)}if(steps!==record.successful_joins||ex!==record.old_exterior||cap!==record.at_least_28||keys.length!==record.excluded)throw Error('receipt counts');return{keys,steps,ex,cap}}

const temp=mkdtempSync(path.join(tmpdir(),'w102-d33-hull-'));
const old=process.env.W102_NATIVE_59984;
try{
 if(!old){
  const b=path.join(root,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native');
  const file=path.join(temp,'rows.bin');
  execFileSync('python3',[path.join(b,'decode-native-59984.py'),path.join(b,'native-59984-physical.json'),file]);
  process.env.W102_NATIVE_59984=file;
 }
 const {g,flags,bank}=prepareRoot([[7,1351]]);
 assert.equal(sha256(flags),input.base_physical);
 const {N,rep,add,sub,opp}=g;
 function arms(d,t){return [...new Set([d,rep[add(d,t)],rep[sub(d,t)]])];}
 const code=(d,t)=>N*Math.min(...arms(d,t))+t,initial=new Map();
 for(let d=1;d<N;d++)if(rep[d]===d&&g.D[d]>=0)initial.set(d,g.D[d]);
 assert.equal(initial.size,109);
 assert.equal(bank.length,1);
 for(const[d,t]of bank[0].cells){assert.ok(!initial.has(d)||initial.get(d)===t);initial.set(d,t);}
 assert.equal(initial.size,119);
 const is=c=>Boolean(initialMask[c>>3]&(1<<(c&7)));
 const kit={initial,F:{G:{...g,code,arms},codec:{sha256},is}};
 const [op='verify',firstText,lastText,target]=process.argv.slice(2);
 assert.ok(op==='verify'||op==='scan');
 const first=op==='scan'?Number(firstText):null,last=op==='scan'?Number(lastText):null;
 if(op==='scan')assert.ok(Number.isInteger(first)&&Number.isInteger(last)&&first>=0&&last>first&&last<=3481&&target&&!existsSync(target));
 const previous=readdirSync(here).filter(f=>/^marks-\d{4}-\d{4}\.json$/.test(f)).sort();
 const seen=new Set,cache=new Map;let cursor=0,joins=0,exterior=0,capacity=0,offered=0;
 const summary=()=>({covered:[0,cursor],conditional_families:seen.size,positive_joins:joins,exterior,capacity,candidates:offered});
 for(const filename of previous){
   const r=read(path.join(here,filename)),[lo,hi]=r.mark_range;
   if(op==='scan'&&lo>=first)break;
   assert.equal(r.specimen,323);assert.deepEqual(r.condition,[1297,33]);assert.equal(r.unique_primary,'7:1351');
   assert.equal(r.initial_signed_mask,input.combined_sha256);assert.equal(r.primary_physical_flags,input.base_physical);
   assert.equal(r.prior_unique_additions,seen.size);assert.equal(lo,cursor);assert.equal(r.packets.length,hi-lo);
   const added=[];
   for(const packet of r.packets){
     assert.equal(packet.mark,cursor);const row=flags.subarray(cursor*N,(cursor+1)*N);
     const v=validate(kit,cursor,row,packet);
     for(const c of v.keys){assert.ok(!seen.has(c));seen.add(c);added.push(c);}
     joins+=v.steps;exterior+=v.ex;capacity+=v.cap;offered+=packet.candidate_count;cursor++;
   }
   assert.deepEqual(added.sort((a,b)=>a-b),r.new_signed_keys);
 }
 if(op==='scan'){
   assert.equal(cursor,first,'Every earlier mark must have its append-only receipt');
   const packets=[],keys=[];const previousCount=seen.size;
   for(let i=first;i<last;i++){
     const row=flags.subarray(i*N,(i+1)*N),{keys:found,receipt}=search(row,initial,initialMask,seen,cache);
     const v=validate(kit,i,row,receipt);assert.deepEqual(v.keys,found);
     for(const c of found){assert.ok(!seen.has(c));seen.add(c);keys.push(c);}
     packets.push({mark:i,...receipt});joins+=v.steps;exterior+=v.ex;capacity+=v.cap;offered+=receipt.candidate_count;cursor++;
   }
   const q={specimen:323,condition:[1297,33],unique_primary:'7:1351',primary_physical_flags:input.base_physical,
     initial_signed_mask:input.combined_sha256,method_sha256:input.search_function_sha256,mark_range:[first,last],
     positive_original_directions:119,prior_unique_additions:previousCount,new_signed_keys:keys.sort((a,b)=>a-b),packets};
   writeFileSync(target,JSON.stringify(q)+'\n',{flag:'wx'});
 }
 console.log(JSON.stringify(summary()));
}finally{
 if(old)process.env.W102_NATIVE_59984=old;else delete process.env.W102_NATIVE_59984;
 rmSync(temp,{recursive:true,force:true});
}
