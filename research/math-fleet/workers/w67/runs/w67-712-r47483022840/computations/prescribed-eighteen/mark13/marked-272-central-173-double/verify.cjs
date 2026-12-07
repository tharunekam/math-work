'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),path=require('node:path');
const words=fs.readFileSync(path.join(__dirname,'E174.txt'),'utf8').trim().split(/\s+/),r=JSON.parse(fs.readFileSync(path.join(__dirname,'receipt.json'),'utf8'));
for(let i=0;i<words.length;i++)for(const [name,field] of [['double','primary'],['double-independent','independent']]){const p=require('./'+name+'.cjs').scanDouble(i,words[i],100000);assert.deepEqual(p,r[field][i]);assert.equal(p.t.limited+p.t.found,0);}
console.log(JSON.stringify({parents:words.length,primary:r.primaryTotals,independent:r.independentTotals}));
