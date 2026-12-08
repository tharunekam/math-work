'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {testParent}=require('./test-parent.cjs'),{lattice,registry}=require('./physical.cjs');
const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8'),plan=JSON.parse(read('index.json')),parents=read('parents.txt').trim().split(/\s+/),reg=registry(lattice(16));
const ids=new Set;let links=0,classes=0,undecided=0;
for(const dir of plan){const rows=JSON.parse(read(dir+'/results.json'));for(const r of rows){assert.ok(!ids.has(r.id));ids.add(r.id);assert.deepEqual(testParent(r.id,parents[r.id]),r);links+=r.physical.length;classes+=r.distinct.length;
 for(const [j,v]of r.distinct.entries()){reg.insert(Uint8Array.from(v,Number));if(r.tests[j].flag){assert.equal(r.id,561);assert.equal(v,read('deep-561/word.txt').trim());const second=require('./deep-561/refinements.cjs').coloured(lattice(16),Uint8Array.from(v,Number));assert.deepEqual(second,JSON.parse(read('deep-561/receipt.json')));if(second.flag)undecided++;}}
}}
assert.equal(undecided,0);console.log(JSON.stringify({parents:ids.size,physicalLinks:links,classesAcrossParents:classes,markedIsomorphismTypes:reg.words.length,openAttachments:undecided}));
