'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const json=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'));
const original=require('./kernel/original/order45'),raw=require('./kernel/original/input').raw();
const b=original.open(raw),Gmod=require('./kernel/graph'),A=require('./apply-one');
const {L,limit}=json('settings.json'),bundle={d:json('inputs/d.json'),low:json('inputs/low.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,json('inputs/'+k+'.json')]))};
if(process.argv.includes('--full-inputs')){assert.deepEqual(b.prerequisites(),json('high/prerequisites.json'));assert.deepEqual(b.inputs(),bundle);}
const G=Gmod.instantiate(b,raw,bundle,L),s=G.scalar();
assert.deepEqual(s,json('scalar.json'));
const extra=json('extra.json');const bank=G.standard(JSON.parse(raw['old-lists.json']));for(const [f,j]of extra)bank.push(G.at(f,j));
const graph=G.search(s,bank,limit);assert.deepEqual(graph,json('graph.json'));const words=graph.words;
const refs=json('references.json'),prior=json('donor.json'),final=json('terminal.json');let live=words.map((_,i)=>i),minimum=null;
assert(new Set(words.map(f=>f.join(','))).size===words.length);
for(const w of words){assert.equal(w[0],0);assert.equal(w.length,45);assert.equal(new Set(w).size,45);assert(w.every(x=>Number.isSafeInteger(x)&&x>=0&&x<45));assert.equal(w.reduce((a,v,i)=>a+(v-i)**2,0),L);}
function price(f,j,count,expected){
  assert(Number.isInteger(j)&&j>=0&&j<4);assert(count>0);
  const row=A.applyOne(45,L,G.at(f,j),words,live);assert.equal(row.count,count);assert.equal(BigInt(row.minimum),BigInt(expected));
  if(minimum===null||row.minimum<minimum)minimum=row.minimum;live=row.next;
}
let index=-1;for(const [i,removed,v]of prior.used){assert(i>index&&i<refs.length);index=i;price(refs[i][0],refs[i][1],removed,v);}
assert.deepEqual(live,prior.next);
for(const [i,j,removed,v]of final.steps){assert.equal(i,live[0]);price(words[i],j,removed,v);}
assert.deepEqual(live,final.next);assert.equal(live.length,0);assert.equal(final.unresolved,false);
const count=require('./kernel/original/prefix-area-counts').counts(44,L)[L];
const result={n:45,L,population:count,covered:true,cuts:s.cuts.length,visits:graph.stats.reduce((v,r)=>v+r.visits,0),terminal:words.length,donorSupports:prior.used.length,freshSupports:final.steps.length,minimum};
assert.deepEqual(result,json('result.json'));console.log(JSON.stringify(result));
