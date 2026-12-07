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

const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),'utf8'));
const oneFive=process.argv.includes('--one-five');
const receipt=read(oneFive?'./one-five-supported.json':'./other-coefficient-pairs.json');
function pairHeights(raw,a,b,primes){const A=BigInt(a),B=BigInt(b),gap=B-A,out=new Map();for(const line of raw.trim().split('\n')){const [u,v]=line.trim().split(/\s+/).map(BigInt);for(const [q,p] of [[u,v],[v,u]]){if(gap%q)continue;const num=p*gap-A*q,den=A*B*q;if(num<=0n||num%den)continue;const h=num/den;let n=(1n+A*h)*(1n+B*h),d=1n;for(const f of primes.map(BigInt)){let e=0;while(n%f===0n){e^=1;n/=f;}if(e)d*=f;}if(n!==1n||h>BigInt(Number.MAX_SAFE_INTEGER)||d>BigInt(Number.MAX_SAFE_INTEGER))throw Error('support or size');out.set(Number(h),Number(d));}}return [...out].sort(([i],[j])=>i-j);}

function oneField(t,r,short){
 const cls=t.map(([h,d])=>common.field(common.heightKernel(h),BigInt(d))),fields=[[0,1],[0,2],[1,2]].map(([i,j])=>String(common.field(cls[i],cls[j])));
 if(r===null){
   const {j,...stored}=short;
   assert.deepEqual(verifyCompressedField(t,fields,stored.period,true),stored);
   return;
 }
 const [first,p,stage,cap,at,work,orbits,solutions]=r;
 const source={X:t.map(row=>row[0]),ds:t.map(row=>row[1]),D:fields,per:[0,1,2].map(i=>i===first?0:1)};
 const ans=firstSieve(source,p,stage,cap,balancedOrbits,false);
 assert.equal(ans.status,'closed');
 assert.deepEqual([ans.at,ans.work,ans.orbits,ans.solutions],[at,work,orbits,solutions]);
}
function spawn(args,input){
 const x=spawnSync(process.execPath,['--max-old-space-size=256',...args],{input,stdio:input?['pipe','inherit','inherit']:'inherit'});
 if(x.error)throw x.error;assert.equal(x.status,0);
}
const mode=process.argv[2]??'--all';
if(mode==='--batch'){
 for(const args of JSON.parse(fs.readFileSync(0,'utf8')))oneField(...args);
}else{
 const raw=fs.readFileSync(new URL('./author-rows-small-summand.txt',import.meta.url),'utf8');
 const anchor=read('./fifteen-prime-anchor-certificate.json'),lower=[];
 assert.equal(raw.trim().split('\n').length,24391);
 if(mode!=='--all'&&mode!=='--projection')throw Error('use --all or --projection');
 const quarterFiber=read('./quarter-pell-first-fiber.json');
 assert.deepEqual(genericCover(quarterFiber.abc),quarterFiber);
 if(oneFive){const control=read('./rubinstein-2-7-15853.json');assert.deepEqual(genericCover(control.abc),control);}
 for(const r of receipt){
   const [a,b]=r.pair,heights=pairHeights(raw,a,b,anchor.primes);assert.equal(heights.length,r.heightCount);
   const plan=threePlan({...anchor,heights},lower,common);assert.equal(plan.todo.length,r.records.length);
   const ids=r.records.flatMap((x,i)=>x===null?[i]:[]);assert.deepEqual(ids,r.short.map(q=>q.j));
   const index=new Map(r.short.map(q=>[q.j,q]));
   if(mode==='--all')for(let i=0;i<plan.todo.length;i+=64){const args=plan.todo.slice(i,i+64).map((q,k)=>[q.t,r.records[i+k],index.get(i+k)]);spawn([fileURLToPath(import.meta.url),'--batch'],JSON.stringify(args));}
   const actual=finishProjection(plan,lower,r.records,common,b);assert.deepEqual(actual,r.projection);
   const expected={};for(const f of r.fibers){assert.deepEqual(genericCover(f.abc),f);expected[f.abc[2]]=f.marks.map(q=>Number(q[0])).filter(x=>heights.some(q=>q[0]===x));}
   assert.deepEqual(expected,actual.positive);
   console.log(JSON.stringify({pair:r.pair,heights:r.heightCount,models:expected}));
 }
}
