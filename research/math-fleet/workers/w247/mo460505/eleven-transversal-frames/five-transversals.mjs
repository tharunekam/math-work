import assert from 'node:assert/strict';
import fs from 'node:fs';
import {c11matrices,canonOrbitMatrix,affineSets,buildFiveAllowed,unrestrictedFive,fiveDomainCheck} from './orbit-profiles.mjs';
const out=c11matrices(5,'B',10000);assert(!out.trunc);
const unique=new Map();for(const a of out.out){const v=canonOrbitMatrix(a);unique.set(JSON.stringify(v),v);}
const matrices=[...unique.values()];assert.equal(matrices.length,1);
const L=buildFiveAllowed(matrices[0]),types=affineSets(5);
const cycle=types.map(t=>unrestrictedFive(L,t.r)),clique=types.map(t=>fiveDomainCheck(L,t.r));
assert(cycle.every(x=>!x.stopped && !x.results.length));assert(clique.every(x=>!x.solutions));
const receipt={matrixRaw:out.out.length,matrices,cycle,clique};
assert.deepEqual(receipt,JSON.parse(fs.readFileSync(new URL('five-receipt.json',import.meta.url),'utf8')));
console.log(JSON.stringify({raw:out.out.length,matrix:matrices[0],cycleSteps:cycle.map(x=>x.steps),cliqueNodes:clique.map(x=>x.nodes)}));
