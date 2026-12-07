import assert from 'node:assert/strict';
import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import * as common from '../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/supported-height-utilities.mjs';
import {threePlan,finishProjection} from '../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/three-height-projection.mjs';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),'utf8'));
const base='../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/';
const proof=read('./mixed-three-inputs.json'),packed=read('./mixed-three-fields.json');
const caps=[[1200,600,3000],[5000,750,12000],[20000,850,50000],[65000,850,100000]];
function expand(r){const [b,at,work,orbits,sol]=r;return[Math.floor(b/4),...caps[b%4],at,work,orbits,sol];}
const records=packed.map(expand);
function one(i,t){
 const cls=t.map(([h,d])=>common.field(common.heightKernel(h),BigInt(d))),D=[[0,1],[0,2],[1,2]].map(([a,b])=>String(common.field(cls[a],cls[b]))),r=records[i];
 assert.equal(new Set(cls.map(String)).size,3);
 const [first,p,s,n,at,w,o,sol]=r,row={X:t.map(z=>z[0]),ds:t.map(z=>z[1]),D,per:[0,1,2].map(j=>j===first?0:1)};
 const q=firstSieve(row,p,s,n,balancedOrbits,false);
 assert.equal(q.status,'closed');assert.deepEqual([q.at,q.work,q.orbits,q.solutions],[at,w,o,sol]);
 for(const c of sol)assert(common.exact(t,BigInt(c)));
}
function build(){
 const anchor=read(base+'fifteen-prime-anchor-certificate.json'),four=read(base+'unanchored-four.json');
 const old=read(base+'unanchored-five-and-six.json').fields.concat(...four.parts.map(k=>read(base+k)));
 const smooth=threePlan(anchor,old,common),data=read(base+'unanchored-three-ordinary.json').rows;
 const lower=old.concat(smooth.todo.map((q,i)=>({triple:q.t,answer:{solutions:data[i]?.[7]??[]}})));
 const small=Array.from({length:300},(_,i)=>[i+1,Number(common.heightKernel((i+2)*(2*i+3)))]);
 const previous=threePlan({...anchor,heights:small},lower,common),table=read('./small-input-fields.json').s;
 assert.equal(previous.todo.length,table.length);
 const inherited=lower.concat(previous.todo.map((q,i)=>({triple:q.t,answer:{solutions:table[i][4]}})));
 const union=new Map(anchor.heights.map(([h,d])=>[h,Number(d)]));
 for(const [h,d] of small){if(union.has(h))assert.equal(union.get(h),d);union.set(h,d);}
 const heights=[...union].sort(([a],[b])=>a-b);
 assert.equal(heights.length,955);
 return {union,inherited,plan:threePlan({...anchor,heights},inherited,common)};
}
function child(args,input){
 const run=spawnSync(process.execPath,['--max-old-space-size=256',...args],{input,stdio:input?['pipe','inherit','inherit']:'inherit'});
 if(run.error)throw run.error;assert.equal(run.status,0);
}
const mode=process.argv[2]??'--all';
if(mode==='--batch'){
 for(const [i,t] of JSON.parse(fs.readFileSync(0,'utf8')))one(i,t);
}else{
 const {union,inherited,plan}=build();assert.equal(plan.todo.length,records.length);
 const actual=finishProjection(plan,inherited,records,common);assert.deepEqual(actual,proof.projection);
 const models={};
 for(const f of proof.fibers){assert.deepEqual(genericCover(f.abc),f);models[f.abc[2]]=f.marks.map(r=>Number(r[0])).filter(x=>union.has(x));}
 assert.deepEqual(models,actual.positive);
 if(mode==='--all'){
    child([fileURLToPath(new URL('./verify-small-input-coefficients.mjs',import.meta.url)),'--all']);
    for(let i=0;i<records.length;i+=64)child([fileURLToPath(import.meta.url),'--batch'],JSON.stringify(plan.todo.slice(i,i+64).map((r,j)=>[i+j,r.t])));
 }else if(mode!=='--projection')throw Error('use --all or --projection');
 console.log(JSON.stringify({heights:union.size,fields:records.length,positive:actual.positive}));
}
