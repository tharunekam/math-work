'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8'),words=read('E174.txt').trim().split(/\s+/);
const {scan}=require('./scan.cjs'),filter=require('./filter.cjs'),primary=require('./weighted.cjs'),second=require('./alternate.cjs'),{control}=require('./control.cjs');
const data=JSON.parse(read('receipt.json'));
for(const c of data.controls){const word=JSON.parse(read('controls.json'))[c[0]];assert.deepEqual(control(word,primary,second,filter),c[1]);}
function independent(i,w){const s={admitted:0,nodes:0,cut:0,yes:0};for(let x=0;x<13;x++)for(let y=x+1;y<13;y++){const z=filter.prepareCore(w,[x,y]);filter.coreFilter(z,(e,L,H,t)=>{s.admitted++;const a=second.colourModel(z,e,L,H,t,100000);s.nodes+=a.nodes;s.cut+=+a.cut;s.yes+=Number(!!a.answer);});}return s;}
assert.equal(words.length,138);
for(const [i,w] of words.entries()){const first=scan(i,w,100000),two=independent(i,w);assert.deepEqual(first,data.primary[i]);assert.deepEqual(two,data.independent[i]);assert.equal(first.t.limited+first.t.feasible+two.cut+two.yes,0);}
console.log(JSON.stringify({parents:words.length,primary:data.primaryTotals,independent:data.independentTotals,controls:data.controls.length}));
