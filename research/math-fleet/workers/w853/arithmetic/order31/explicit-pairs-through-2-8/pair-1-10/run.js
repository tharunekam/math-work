'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8');
const s=require('./tooling/loader')({...JSON.parse(read('tooling/stock-inputs.json')),'energy-dual-check.js':read('tooling/energy-dual-check.js')});
const P=require('./kernel')(s,require('./tooling/fit-price.cjs').fitAndCertify,require('./tooling/energy-dual').assign,JSON.parse(read('prior.json')));
const data=JSON.parse(read('data.json')),want=JSON.parse(read('receipt.json'));
const got=P.verify(data);
if(JSON.stringify(got)!==JSON.stringify(want))throw Error('saved receipt differs');
if(process.argv.includes('--regenerate')){const rebuilt=P.make(data.pair);if(JSON.stringify(rebuilt)!==JSON.stringify(data))throw Error('different original regeneration');}
console.log(JSON.stringify(got));
