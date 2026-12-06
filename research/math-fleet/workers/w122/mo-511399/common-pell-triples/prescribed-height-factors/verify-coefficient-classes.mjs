import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as paired from '../../projective-grids/complete-three-fibers.mjs';
import * as fields from '../../projective-grids/nine-unrestricted-fibers.mjs';
import * as single from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import * as balanced from '../../projective-grids/balanced-pell-orbits.mjs';
const available={'complete-three-fibers.mjs':paired,'nine-unrestricted-fibers.mjs':fields,'single-orbit-exponent-sieve.mjs':single,'balanced-pell-orbits.mjs':balanced};
function reverseClass(H,original,modules,cap=12000) {
 const {factor,solve,checkAll}=modules('complete-three-fibers.mjs'),{field,period}=modules('nine-unrestricted-fibers.mjs');
 const {firstSieve}=modules('single-orbit-exponent-sieve.mjs'),{balancedOrbits}=modules('balanced-pell-orbits.mjs');
 const kernel=n=>factor(n).reduce((v,[p,e])=>e%2?v*BigInt(p):v,1n);
 if(H.some(h=>!Number.isSafeInteger(1+h*original)))throw Error('unsafe input');
 const ds=H.map(h=>kernel(1+h*original)),s=H.map(h=>kernel(h));
 const pairs=[[0,1],[0,2],[1,2]],fields=pairs.map(([i,j])=>field(field(s[i],s[j]),field(ds[i],ds[j])));
 const periods=fields.map(d=>period(d,cap));
 const row={X:H,ds:ds.map(String),D:fields.map(String),per:periods};
 if(fields.includes(1n)){const r=solve(H,row.ds,true),c=checkAll(H,[r],[row.ds]);return{H,original,ds:row.ds,fields:row.D,method:'split',solutions:r.sol,checks:c.pairs};}
 if(!Number.isFinite(Math.min(...periods)))return{H,original,ds:row.ds,fields:row.D,method:'unresolved'};
 const z=[...periods].sort((a,b)=>a-b);
 const omitted=periods.indexOf(Math.max(...periods)),center=[2,1,0][omitted],order=[center,...[0,1,2].filter(i=>i!==center)];
 const hh=order.map(i=>H[i]),dd=order.map(i=>row.ds[i]);
 if(z[1]<=1000&&2n*BigInt(hh[1])*BigInt(hh[2])!==BigInt(hh[0])*BigInt(hh[1]+hh[2])){try{const r=solve(hh,dd,true),c=checkAll(hh,[r],[dd]);return{H,original,ds:row.ds,fields:row.D,method:'paired',order,solutions:r.sol,checks:c.pairs};}catch(e){if(!String(e).includes('inconclusive precision'))throw e;}}
 let r;try{r=firstSieve(row,251,15,100000,balancedOrbits)}catch{r=firstSieve(row,65000,850,100000,balancedOrbits);}
 return{H,original,ds:row.ds,fields:row.D,method:'single',solutions:r.solutions,checks:r.work,orbits:r.orbits,stage:r.at};
}
const ledger=JSON.parse(await readFile(new URL('./immutable-classes.json',import.meta.url),'utf8'));
const sample=JSON.parse(await readFile(new URL('../all-five-twist-pools/twist-inputs.json',import.meta.url),'utf8'));
assert.equal(ledger.length,33);
for(const [i,data] of ledger.entries()){
 const shape=sample.shapes[Math.floor(i/3)],h=shape.marks.slice(0,3).map(Number),a=Number(shape.abc[i%3]);
 assert.deepEqual(data.H,h);assert.equal(data.original,a);
 const replay=reverseClass(h,a,key=>available[key]);assert.deepEqual(replay,data);
 assert.ok(replay.solutions.includes(String(a)));
}
console.log('Verified all',ledger.length,'unrestricted coefficient square classes');
