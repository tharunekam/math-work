'use strict';
const {oneOutside}=require('./one217.cjs'),{system}=require('./restoration.cjs'),{lattice,registry}=require('./physical.cjs'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const read=p=>fs.readFileSync(path.join(__dirname,p)),J=p=>JSON.parse(read(p)),Q=JSON.parse(zlib.gunzipSync(read('order12.json.gz')).toString('ascii')),K=lattice(14),reg=registry(K),R=J('receipt.json');let row=0,total=0;
for(const q of[135,136])for(const[id,w]of Q['s12e'+q].entries()){
 const g=system(12,w),a=oneOutside(w,false),b=oneOutside(w,true);assert.ok(!a.open&&!b.open);assert.deepEqual(a.flags,b.flags);
 assert.deepEqual([q,id,a.counts,b.counts],[R.rows[row].q,R.rows[row].id,R.rows[row].primary,R.rows[row].second]);row++;
 for(const[z,c]of a.flags){const s=Array.from(c,Number),v=Uint8Array.from(K.points,([a,b,c])=>a>1?g.bits[1<<(a-2)|1<<(b-2)|1<<(c-2)]:b===1?Number(c-2!==z):(s[g.index[1<<(b-2)|1<<(c-2)]]>>a)&1);
 assert.equal(v.reduce((a,b)=>a+b),217);assert.ok(!v.some((x,i)=>x&&K.other[i].some(r=>r.every(t=>v[t]))));reg.insert(v);total++;}
}assert.equal(total,9352);assert.equal(reg.words.length,460);assert.deepEqual(reg.words.map(v=>v.join('')),read('marked-217.txt').toString('ascii').trim().split(/\s+/));console.log(JSON.stringify({ordinaryParents:row,physicalLabels:total,markedClasses:reg.words.length}));
