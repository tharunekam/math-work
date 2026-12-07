'use strict';
const fs=require('node:fs'),path=require('node:path'),read=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
const s=require('./tooling/loader')({...JSON.parse(read('tooling/stock-inputs.json')),'energy-dual-check.js':read('tooling/energy-dual-check.js')});
const result=require('./analyze')(s,require('./all-first-minors'),[0,3,1,2],[2,3,1,4,5,6,7,8,9,10,11,12,13,14,15],true);
if(JSON.stringify(result)!==JSON.stringify(require('./result.json')))throw Error('original recovery differs');console.log(JSON.stringify(result.nested));
