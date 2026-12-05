import assert from 'node:assert/strict';
import {readFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {study,folder,read} from './inputs.mjs';

const digest=b=>createHash('sha256').update(b).digest('hex');
const add=(x,y)=>x||y?(x+y)%3+3*add(Math.floor(x/3),Math.floor(y/3)):0;
const neg=x=>add(x,x),rep=x=>Math.min(x,neg(x));
const temp=mkdtempSync(join(tmpdir(),'w102-867-'));
try{
 const command=fileURLToPath(new URL('./verify-ambient-867.mjs',import.meta.url));
 execFileSync(process.execPath,['--max-old-space-size=80',command],{env:{...process.env,W102_EXPORT_867:temp},stdio:'inherit'});
 const lines=(f)=>readFileSync(join(temp,f),'utf8').trim().split('\n').map(l=>l.split(' ').map(Number));
 const baseline=new Map(lines('initial.txt'));
 const rows=lines('cases.txt').map(r=>({id:r[0],space:r[1],template:r[2],pairs:Array.from({length:13},(_,j)=>r.slice(3+2*j,5+2*j))}));
 const old=read(folder+'/ambient-867.json'),doc=read(folder+'/ambient-867-fragments.json');
 const raw=inflateSync(Buffer.from(read(study+'/short-domain/nonvector-fragments.json').data,'base64'));
 assert.equal(digest(raw),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
 const F=JSON.parse(raw),mask=inflateSync(Buffer.from(read(study+'/short-domain/general-pairs-second-forbidden-sums.json').bitmask_zlib_base64,'base64'));
 assert.equal(digest(mask),doc.recent_mask_sha256);
 const remaining=new Set(old.remaining_design_ids);
 let joins=0;
 for(const {id,space,template,fragment,joins:trace} of doc.join_obstructions){
   assert(remaining.delete(id));const m=rows[id];assert.equal(m.id,id);assert.equal(m.space,space);assert.equal(m.template,template);
   const points=new Set(F[fragment][1]),D=new Map([...baseline,...m.pairs]);
   for(const [x,y,z]of trace){assert(x!==y&&points.has(x)&&points.has(y)&&!points.has(z));const d=rep(add(x,neg(y)));assert.equal(D.get(d),add(x,add(y,z)));points.add(z);joins++;}
   assert.equal(points.size,28);
 }
 for(const [id,d,s] of doc.mask_obstructions){assert(remaining.delete(id));assert(rows[id].pairs.some(([a,b])=>a===d&&b===s));const k=2187*d+s;assert(mask[k>>3]&(1<<(k%8)));}
 assert.deepEqual([...remaining],doc.remaining_design_ids);
 console.log(JSON.stringify({new_fragment_rejections:doc.join_obstructions.length,physical_joins:joins,additional_signed_rejections:doc.mask_obstructions.length,remaining:remaining.size}));
}finally{rmSync(temp,{recursive:true,force:true});}
