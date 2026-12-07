import assert from 'node:assert/strict';
import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import * as common from './supported-height-utilities.mjs';
import {threePlan,finishProjection} from './three-height-projection.mjs';
import {verifyCompressedField} from './compressed-principal-cycle.mjs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),'utf8'));
const manifest=read('./unanchored-three.json'),data=read('./unanchored-three-ordinary.json').rows;
const compressed=new Map(manifest.periods);
assert.equal(data.length,19174);
assert.deepEqual(data.flatMap((r,i)=>r===null?[i]:[]),[...compressed.keys()]);
function fieldRow(index,t,direct=false){
 const c=t.map(([h,d])=>common.field(common.heightKernel(h),BigInt(d)));
 assert.equal(new Set(c.map(String)).size,3);
 const fields=[[0,1],[0,2],[1,2]].map(([i,j])=>String(common.field(c[i],c[j])));
 const r=data[index];
 if(r===null)return verifyCompressedField(t,fields,compressed.get(index),direct);
 const [first,p,h,n,at,work,orbits,solutions]=r;
 const row={X:t.map(z=>z[0]),ds:t.map(z=>z[1]),D:fields,per:[0,1,2].map(j=>j===first?0:1)};
 const result=firstSieve(row,p,h,n,balancedOrbits,false);
 assert.equal(result.status,'closed');
 assert.deepEqual([result.at,result.work,result.orbits,result.solutions],[at,work,orbits,solutions]);
 for(const x of solutions)assert(common.exact(t,BigInt(x)));
}
function inputs(){
 const anchor=read('./fifteen-prime-anchor-certificate.json'),prior=read('./unanchored-five-and-six.json'),four=read('./unanchored-four.json');
 const lower=prior.fields.concat(...four.parts.map(read));
 assert.equal(lower.length,4254);
 assert.equal(anchor.source.normalized_sha256,manifest.sourceSHA256);
 assert.equal(anchor.heights.length,757);
 const plan=threePlan(anchor,lower,common);
 assert.equal(plan.todo.length,data.length);
 return {anchor,lower,plan};
}
function projection(ctx){
 const {anchor,lower,plan}=ctx;
 const out=finishProjection(plan,lower,data,common);
 assert.deepEqual(out,manifest.projection);
 const fibers=read('../luca-najman-neighbors/regular-63-and-three-inputs.json').bounded.full;
 assert.equal(fibers.length,19);
 const supported={};
 for(const f of fibers){assert.deepEqual(genericCover(f.abc),f);supported[f.abc[2]]=f.marks.map(r=>Number(r[0])).filter(x=>anchor.heights.some(([h])=>h===x));}
 assert.deepEqual(supported,out.positive);
 console.log(JSON.stringify(out.positive));
}
function checkCompressed(plan){
 const counts={lines:0,seeds:0,work:0};
 for(const id of compressed.keys()){
   const actual=fieldRow(id,plan.todo[id].t,true);
   for(const key of Object.keys(counts))counts[key]+=actual[key];
 }
 assert.deepEqual(counts,{lines:1497,seeds:671,work:2472});
 console.log(JSON.stringify(counts));
}
function child(args,input){
 const run=spawnSync(process.execPath,['--max-old-space-size=256',...args],{stdio:input?['pipe','inherit','inherit']:'inherit',input});
 if(run.error)throw run.error;
 assert.equal(run.status,0);
}
const mode=process.argv[2]??'--all';
if(mode==='--batch'){
 for(const [i,t] of JSON.parse(fs.readFileSync(0,'utf8')))fieldRow(i,t);
}else{
 const ctx=inputs();
 if(mode==='--projection')projection(ctx);
 else if(mode==='--compressed')checkCompressed(ctx.plan);
 else if(mode==='--fields'){
   const lo=Number(process.argv[3]),hi=Number(process.argv[4]);
   assert(Number.isInteger(lo)&&Number.isInteger(hi)&&0<=lo&&lo<=hi&&hi<=data.length);
   for(let i=lo;i<hi;i++)fieldRow(i,ctx.plan.todo[i].t);
 }else if(mode==='--all'){
   child([fileURLToPath(new URL('./verify-unanchored-four.mjs',import.meta.url)),'--all']);
   for(let i=0;i<data.length;i+=64){
     const batch=ctx.plan.todo.slice(i,i+64).map((row,j)=>[i+j,row.t]);
     child([fileURLToPath(import.meta.url),'--batch'],JSON.stringify(batch));
   }
   checkCompressed(ctx.plan);
   projection(ctx);
 }else throw Error('use --all, --projection, --compressed, or --fields START END');
}
