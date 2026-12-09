'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const {audit}=require('./full-outcome.js');
const read=f=>JSON.parse(fs.readFileSync(f));
function check(p){
 const raw=Buffer.from(JSON.stringify(p.data)+'\n');
 const blob=crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
 assert.equal(p.gitBlob,blob);
}
const models=read('../center-four-rim/low-angular-models.json'),inventory=read('word-inventory.json');
const frames=[0,1,2,3,4,5,6,7].map(m=>{
 const f=read('frame-'+m+'.json'),seen=new Set();assert.equal(f.model,m);
 assert.equal(f.wordTableBlob,inventory[m].archiveGitBlob);assert.equal(f.wordCount,inventory[m].words);
 let next=0;
 for(const packet of f.projectionPackets){
  check(packet);const z=packet.data;assert.equal(z.model,m);assert.equal(z.start,next);
  for(const row of z.rows){assert(row.word.length===3&&row.word.every(a=>Number.isInteger(a)&&a>=0&&a<8));
   const k=row.word.join();assert(!seen.has(k));seen.add(k);}
  next+=z.rows.length;assert.equal(z.end,next);
 }
 assert.equal(next,f.wordCount);assert.equal(next+inventory[m].identicallyImpossible,512);
 check(f.coordinates);assert.equal(f.coordinates.data.genericOpen,false);
 const basis=f.coordinates.data.support,grades=[];
 for(const packet of f.physicalPackets){check(packet);assert.equal(packet.data.model,m);assert.equal(packet.data.a,grades.length);
  grades.push(...packet.data.rows);assert.equal(packet.data.b,grades.length);}
 assert.deepEqual(grades.map(r=>r.h),basis);assert.equal(f.possibleFirstPolynomials,basis.length);
 const gcd=(a,b)=>b?gcd(b,a%b):a,N=f.phaseOrder;
 const phases=Array.from({length:Math.floor(N/2)},(_,i)=>i+1).filter(t=>gcd(t,N)===1).length;
 for(const r of grades){assert.equal(r.physical,(r.h.length-1)*phases);assert.equal(r.physical,r.inadmissible+r.excluded+r.tails.length);}
 assert.equal(f.physicalBindings,grades.reduce((a,r)=>a+r.physical,0));
 assert.equal(f.openBindings,grades.reduce((a,r)=>a+r.tails.length,0));return f;
});
const outcome=audit(models,frames);assert.deepEqual(outcome,read('full-outcome.json'));assert.equal(outcome.unresolved,0);
console.log('Verified',frames.length,'explicit frames and',outcome.transfers.length,'unit-phase transports;',outcome.signedBindings,'signed embeddings,',outcome.intervalTails,'exact interval tails,',outcome.unresolved,'unresolved.');
