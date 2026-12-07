'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {foldedTwenty}=require('./folded-twenty.cjs');
const result=foldedTwenty();
assert.deepEqual(result,JSON.parse(fs.readFileSync(path.join(__dirname,'reflection-fixed.json'),'utf8')));
console.log(JSON.stringify(result,null,2));
