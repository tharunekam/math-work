'use strict';
const fs=require('node:fs'),path=require('node:path');
const file=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
const s=require('./tooling/loader')({...JSON.parse(file('tooling/stock-inputs.json')),'energy-dual-check.js':file('tooling/energy-dual-check.js')});
const K=require('./kernel')(s,require('./tooling/fit-price.cjs').fitAndCertify,require('./tooling/energy-dual').assign,JSON.parse(file('prior.json')));
const wanted=JSON.parse(file('receipts.json'));let total=0n,leaves=0;
for(const exp of wanted){const result=K.verify(K.make(exp.pair));if(JSON.stringify(result)!==JSON.stringify(exp))throw Error('wrong record '+exp.pair);total+=BigInt(result.strict);leaves+=result.leaves;console.log(JSON.stringify(result));}
if(total!==2439106756893710884012032000000n||leaves!==1051)throw Error('eight-pair coverage');
console.log(JSON.stringify({order:31,newWholePairs:8,wholeStrict:856,leaves,strict:String(total)}));