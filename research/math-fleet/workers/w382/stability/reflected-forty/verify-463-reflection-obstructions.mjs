import assert from 'node:assert/strict';
import {readFileSync,mkdirSync,writeFileSync} from 'node:fs';
import {signedProgressions,coreSolver,fourHoles,uncovered} from './generate-reflection-obstructions.mjs';
import {extractResolution,verifyResolution} from './reflection-resolution.mjs';
const cores=JSON.parse(readFileSync(new URL('./reflection-463.json',import.meta.url),'utf8'));
const physical=signedProgressions(45),solver=coreSolver(45,physical);
assert.equal(physical.length,1272);
const every=fourHoles();assert.equal(every.length,148995);assert.equal(uncovered(every,cores).length,0);
assert.equal(cores.length,463);
const output=process.argv[2];if(output)mkdirSync(output,{recursive:true});
let bases=0,steps=0;
for(const [i,C] of cores.entries()){
 assert(C.every((x,j)=>Number.isInteger(x)&&x>=1&&x<=45&&(j===0||C[j-1]<x)));
 const mask=C.reduce((v,x)=>v|(1n<<BigInt(x-1)),0n),tree=solver(mask,true);assert.notEqual(tree,true);
 const proof=extractResolution(physical,tree);verifyResolution(45,C,proof);
 bases+=proof.base.length;steps+=proof.steps.length;
 if(output)writeFileSync(output+'/core-'+String(i).padStart(3,'0')+'.json',JSON.stringify({sites:C,...proof})+'\n');
}
assert.equal(bases,103787);assert.equal(steps,1052597);
console.log(JSON.stringify({physicalRows:physical.length,cores:cores.length,allFourHolePlacements:every.length,baseRows:bases,resolutionSteps:steps}));
