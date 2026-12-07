'use strict';
const fs=require('node:fs'),path=require('node:path'),read=x=>fs.readFileSync(path.join(__dirname,x),'utf8');
const s=require('./tooling/loader')({...JSON.parse(read('tooling/stock-inputs.json')),'energy-dual-check.js':read('tooling/energy-dual-check.js')});
const assignment=require('./tooling/energy-dual'), refs=require('./references/gibbs')(s,[require('./references/swap12.json'),require('./references/swap23.json'),require('./cycle/result.json').reference],assignment.energyDual);
const K=require('./kernel')(s,require('./tooling/fit-price.cjs').fitAndCertify,assignment.assign,require('./prior.json'),refs);const data=require('./data.json'),got=K.verify(data);if(JSON.stringify(got)!==JSON.stringify(require('./receipt.json')))throw Error('receipt mismatch');if(process.argv.includes('--regenerate')&&JSON.stringify(K.make(data.pair,30))!==JSON.stringify(data))throw Error('regeneration differs');console.log(JSON.stringify(got));
