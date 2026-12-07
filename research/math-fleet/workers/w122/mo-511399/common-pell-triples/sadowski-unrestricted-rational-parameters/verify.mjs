import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {characterData,contactTable,extraInputs} from './characters.mjs';
import {makeRows,factorPolePairs,separatePoleCount} from './pole-search.mjs';

const expected=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
const serial=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v));
const data=serial(characterData());
assert.deepEqual(data.characters,expected.characters);
assert.deepEqual(data.W,expected.wronskian);
assert.deepEqual(data.W.map(a=>a.length-1),[35,56]);
const table=contactTable(data);
assert.deepEqual(table,expected.strata);
for(const loc of table){
  if(JSON.stringify(loc.factor)===JSON.stringify(['8','0','1']))continue;
  assert.ok(loc.K<=5&&loc.defect<=20);
}
assert.deepEqual(extraInputs(),expected.extra);
for(const [index,p] of [101,103].entries()){
  const {candidates,rows}=makeRows(p);
  assert.equal(candidates,1684);
  assert.equal(rows.length,962);
  assert.equal(rows.filter(v=>v.origin).length,417);
  assert.deepEqual(factorPolePairs(p,rows),expected.census[index]);
  if(p===103)assert.deepEqual(separatePoleCount(p,rows),expected.direct);
}
assert.deepEqual(expected.census[0].pairs,expected.census[1].pairs);
assert.deepEqual(expected.census[0].pairs,expected.direct.pairs);
assert.equal(expected.direct.pairs.length,10);
assert.equal(expected.direct.tested,400737);
const centered=[];for(let R=-521;R<=521;R++)for(let s=1;s<=91;s+=2){if((R-59)%66===0&&R*R-33*s*s===-512)centered.push([R,s]);}
assert.deepEqual(centered,[[59,11]]);
let R=59n,s=11n;const first=[];
for(let k=0;k<10;k++){
  const r=(R-92n)/33n;
  assert.equal(R*R-33n*s*s,-512n);
  assert.equal((r+1n)%8n,0n);
  assert.equal((s-3n)%8n,0n);
  if(k)first.push(String(r));
  [R,s]=[1057n*R+6072n*s,184n*R+1057n*s];
}
assert.deepEqual(first.slice(0,3),['3911','8273743','17490694679']);
for(const [x,y] of [[3912n,89878906117n],[18704n,939544499655n]]){
  assert.equal((1n+x)*(1n+11740n*x)*(1n+11490526n*x),y*y);
}
console.log(JSON.stringify({curves:[101,103],retained:10,orderedPairs:400737,realContact:5,realDefect:20}));
