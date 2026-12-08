'use strict';
const {primeAlgebra}=require('./prime-polynomial.js');
const {records,scan}=require('./residue-scan.js');
function projective(model,prime,factors){if(prime<3||!(prime%2))throw Error('odd prime required');for(let i=3;i*i<=prime;i+=2)if(prime%i===0)throw Error('composite modulus');const K=primeAlgebra(prime),B=records(model),rows=[];for(let u=1;u<prime;u++)if(u<=K.inv(u))rows.push(scan(model,factors,prime,u,B));return {model,prime,projectivePhasePairs:rows.length,excluded:rows.filter(r=>!r.possible).length,rows};}
module.exports={projective};
if(require.main===module){const fs=require('fs'),assert=require('node:assert/strict'),[file]=process.argv.slice(2),all=JSON.parse(fs.readFileSync(file));for(const candidate of Array.isArray(all)?all:[all]){const c=projective(candidate.model,candidate.prime,require('./factors-'+candidate.model+'.json'));assert.deepEqual(c,candidate);console.log(c.model,c.prime,c.projectivePhasePairs,c.excluded);}}
