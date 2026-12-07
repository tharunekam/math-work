'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),words=fs.readFileSync(path.join(__dirname,'marked-roots.txt'),'utf8').trim().split(/\s+/);
const m=require('./inverse-independent-all.cjs').independentInverse(words);assert.equal(m.checkedPairs,11016);assert.equal(m.uniqueOld,0);assert.deepEqual(m.cases,[]);console.log(JSON.stringify(m));
