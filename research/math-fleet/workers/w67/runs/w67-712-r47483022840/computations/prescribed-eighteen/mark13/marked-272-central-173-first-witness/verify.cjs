'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),r=JSON.parse(fs.readFileSync(__dirname+'/witness.json','utf8'));
for(const d of [r.primary,r.independent]){const w=d.graph.word,edges=new Set;let at=0;
for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++){if(w[at++]==='1')edges.add([a,b,c].join(','));}
const has=(a,b,c)=>edges.has([a,b,c].sort((x,y)=>x-y).join(','));assert.equal(edges.size,272);assert.equal(Array.from({length:13},(_,i)=>has(i,13,14)).filter(Boolean).length,11);
let checks=0;for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)for(let e=c+1;e<15;e++){assert.ok(!(has(a,b,c)&&has(a,b,e)&&has(a,c,e)&&has(b,c,e)));checks++;}
const degrees=Array.from({length:15},(_,i)=>[...edges].filter(x=>x.split(',').map(Number).includes(i)).length);assert.deepEqual(degrees,d.graph.degrees);assert.equal(272-Math.min(...degrees),218);assert.equal([...edges].filter(x=>x.split(',').map(Number).every(v=>v<13)).length,173);
assert.equal(checks,1365);}
console.log('Both labelled fifteen-point witnesses passed.');
