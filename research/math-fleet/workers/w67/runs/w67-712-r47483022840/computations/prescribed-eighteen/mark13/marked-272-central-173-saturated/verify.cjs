'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),zlib=require('node:zlib');
const read=p=>fs.readFileSync(path.join(__dirname,p)),J=p=>JSON.parse(read(p));
const {saturatedSelection}=require('./maximum173.cjs'),{lattice,registry}=require('./physical.cjs'),{scan}=require('./scan173.cjs'),{secondary}=require('./secondary173.cjs'),{enumerateProfile}=require('./enumerate173.cjs');
const words=zlib.gunzipSync(read('E173.gz')).toString('ascii').trim().split(/\s+/),chosen=saturatedSelection(words).ids,K=lattice(15),reg=registry(K),perm=[13,14,...Array.from({length:13},(_,i)=>i)],indices=K.points.map(([a,b,c])=>K.index[(1<<perm[a])|(1<<perm[b])|(1<<perm[c])]);
function rows(parts){return parts.flatMap(dir=>J(dir+'/rows.json'));}
const primary=rows(J('primary.json')),independent=rows(J('independent.json')),meta=J('manifest.json');assert.deepEqual(primary.map(r=>r.id),chosen);assert.deepEqual(independent.map(r=>r.id),chosen);
let profiles=0,assignments=0;
for(const[i,id]of chosen.entries()){
 const first=scan(id,words[id],50000),other=secondary(id,words[id],100000);
 assert.deepEqual(first,primary[i]);assert.deepEqual(other,independent[i]);assert.equal(first.undecided.length+other.undecided.length,0);assert.equal(first.t.intervals,other.profiles);
 assert.deepEqual(first.witnesses.map(r=>r.slice(0,3)),other.feasible.map(r=>r.slice(0,3)));
 for(const[x,y,e]of first.witnesses){profiles++;const result=enumerateProfile(words[id],[x,y],e);assignments+=result.words.length;for(const w of result.words)reg.insert(Uint8Array.from(indices,i=>+w[i]));}
}
const output=reg.words.map(w=>w.join(''));assert.deepEqual(output,read('marked-272-central173.txt').toString('utf8').trim().split(/\s+/));assert.deepEqual([profiles,assignments,reg.words.length],meta.counts);console.log(JSON.stringify({ordinaryParents:chosen.length,feasibleProfiles:profiles,labelledRootAssignments:assignments,markedClasses:reg.words.length}));
