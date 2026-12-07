'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),{testParent}=require('./test-parent.cjs');
const words=fs.readFileSync(__dirname+'/parents.txt','utf8').trim().split(/\s+/);
const archive=JSON.parse(fs.readFileSync(__dirname+'/results.json','utf8'));
let links=0,classes=0,undecided=0;
for(const old of archive){const got=testParent(old.id,words[old.id]);assert.deepEqual(got,old);links+=got.physical.length;classes+=got.distinct.length;undecided+=got.tests.filter(x=>x.flag).length;}
console.log(JSON.stringify({parents:archive.length,links,classesAcrossParents:classes,undecided}));
