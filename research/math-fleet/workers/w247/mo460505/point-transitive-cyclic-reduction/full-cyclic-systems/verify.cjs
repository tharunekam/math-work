#!/usr/bin/env node
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const input=JSON.parse(fs.readFileSync(path.join(__dirname,"systems.json"),"utf8"));
const n=133;
const subtract=(x,y)=>x>=y?x-y:x+n-y;
const translate=(S,t)=>S.map(v=>(v+t)%n).sort((a,b)=>a-b);
const key=S=>S.join(",");
function build(generators) {
  const f=new Int16Array(n).fill(-1);
  f[0]=0;
  assert.equal(generators.length,22);
  for(const L of generators)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j) {
    const d=subtract(L[j],L[i]);
    assert.ok(d>0 && f[d]===-1);
    f[d]=subtract(L[3-i-j],L[i]);
  }
  assert.ok(f.every(x=>x>=0));
  const third=Array.from({length:n},(_,a)=>
    Uint8Array.from({length:n},(_,b)=>(a+f[subtract(b,a)])%n));
  const lines=new Set();
  for(let a=0;a<n;a++)for(let b=0;b<n;b++) {
    const c=third[a][b];
    assert.equal(third[b][a],c);
    assert.equal(third[a][c],b);
    if(a===b)assert.equal(c,a);
    else {
      assert.ok(c!==a && c!==b);
      lines.add(key([a,b,c].sort((x,y)=>x-y)));
    }
  }
  assert.equal(lines.size,2926);
  return third;
}
function analyse(third,basePlane) {
  const orbit=new Set();
  for(let t=0;t<n;t++) {
    const P=translate(basePlane,t);
    const points=new Set(P);
    for(const a of P)for(const b of P)assert.ok(points.has(third[a][b]));
    orbit.add(key(P));
  }
  assert.equal(orbit.size,133);
  // Translation accounts for every triple. Each global triple has three
  // translates which contain the origin, since 3 is coprime to 133.
  const histogram={}, small=new Map(), queue=new Uint8Array(n);
  const stamp=new Uint16Array(n);
  let ticket=0;
  for(let b=1;b<n;b++)for(let a=1;a<b;a++) {
    if(third[0][a]===b)continue;
    ticket++;
    queue[0]=0;queue[1]=a;queue[2]=b;
    stamp[0]=stamp[a]=stamp[b]=ticket;
    let size=3;
    for(let i=1;i<size && size<n;i++)for(let j=0;j<i;j++) {
      const z=third[queue[i]][queue[j]];
      if(stamp[z]!==ticket) {
        stamp[z]=ticket;
        queue[size++]=z;
        if(size===n)break;
      }
    }
    histogram[size]=(histogram[size]??0)+1;
    if(size<133) {
      const P=Array.from(queue.slice(0,size)).sort((x,y)=>x-y);
      small.set(key(P),P);
    }
  }
  assert.equal(ticket,8580);
  // Count global translation orbits of every proper generated subsystem.
  const unique=new Map();
  for(const P of small.values()) {
    const isomorphismKey=P.map(t=>key(P.map(v=>subtract(v,t)).sort((a,b)=>a-b))).sort()[0];
    unique.set(isomorphismKey,P);
  }
  const properGenerated={};
  for(const P of unique.values()) {
    const orbitSize=new Set(Array.from({length:n},(_,t)=>key(translate(P,t)))).size;
    properGenerated[P.length]=(properGenerated[P.length]??0)+orbitSize;
  }
  assert.equal(properGenerated[13],133);
  const globalTriples=Object.fromEntries(Object.entries(histogram).map(([k,v])=>[k,v*133/3]));
  return {rootNoncollinearTriples:histogram,globalNoncollinearTriples:globalTriples,
          distinctProperTripleGeneratedSubsystems:properGenerated};
}
const results=input.map(model=>model.extensions.map(extra=>
  analyse(build(model.commonGenerators.concat(extra)),model.plane)));
assert.deepEqual(results.flat().map(r=>r.rootNoncollinearTriples[7]??0),
                 [0,0,0,0,0,0,84,84]);
for(const row of results.flat())assert.equal(row.rootNoncollinearTriples[13],780);
console.log(JSON.stringify(results,null,2));
