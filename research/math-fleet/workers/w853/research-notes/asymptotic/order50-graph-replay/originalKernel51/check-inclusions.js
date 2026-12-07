"use strict";
const assert=require('node:assert/strict'),cp=require('node:child_process'),path=require('node:path');
const K=require('./kernel-modules-and-derived.json'),rows=require('./containment.json');
function run(mode,L){return JSON.parse(cp.execFileSync(process.execPath,[path.join(__dirname,'replay.js'),mode,String(L)],{maxBuffer:3000000}));}
for(const r of rows){const old=K.data['repairs.json'].find(x=>x.L===r.L),ordinary=run('prior',r.L),fresh=run('inherit',r.L);
 assert.deepEqual(ordinary.local,fresh.local);assert.deepEqual(ordinary.price,fresh.price);assert.deepEqual(r.cuts,fresh.cuts);
 const previously=old.cuts.filter(x=>!x[6]),active=fresh.cuts.filter(x=>!x[6]);
 const contains=active.map(([l,h,b,g,c,j])=>previously.findIndex(([l0,h0,b0,g0,c0,j0])=>l>=l0&&h<=h0&&b<=b0&&g<=g0&&c<=c0&&j<=j0));
 assert(contains.every(i=>i>=0));assert.deepEqual(contains,r.coveringIndices);assert.equal(old.sha256,r.priorStream);assert.equal(old.receipt.seen,r.priorCount);assert.equal(old.receipt.unproved,0);
 console.log(r.L,active.length,'subsets of certified boxes');
}
