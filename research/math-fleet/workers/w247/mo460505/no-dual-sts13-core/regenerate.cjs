'use strict';
const assert=require('node:assert/strict');
const models=require('./models.json');
const {geometry}=require('./traces.cjs');
const {allRanks}=require('./arithmetic.cjs');
const c=Number(process.argv[2]);assert(c===0||c===1);
const result=allRanks(geometry(models,c));
assert.deepEqual(result.pass.map(p=>p.k),c===0?[5051]:[1294,5227,8554,9039]);
console.log(JSON.stringify({core:c,cases:result.cases,mod3Survivors:result.pass.map(p=>p.profile),mod5Survivors:0}));
