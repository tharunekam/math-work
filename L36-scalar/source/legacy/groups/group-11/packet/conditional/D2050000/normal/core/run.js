'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const high=require('./high/run'),base=require('./high/order48').open(high.originals()),inputs=require('./production/inputs.json'),verify=require('./cases').certify;
if(process.argv.includes('--full-inputs'))assert.deepEqual(base.inputs(),inputs);
const data=require('./expected.json'),args=process.argv.slice(2).filter(v=>/^\d+$/.test(v)).map(Number),out=[];
for(const L of args.length?args:Object.keys(data).map(Number)){const z=verify(base,inputs,L);assert.deepEqual(z,data[L]);out.push(L);}
console.log(JSON.stringify({order:48,energies:out,originalInputs:process.argv.includes('--full-inputs')}));
