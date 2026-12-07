'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {makeContext}=require('./opposite.cjs'),{independentTails}=require('./independent.cjs'),
  {enumerateMode}=require('./enumerate.cjs'),{speedWord,fastStats}=require('./fast-opposite.cjs'),
  {boundaryProjection,makePruner}=require('./boundary-projection.cjs');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'equality-21.json'),'utf8'));
const ctx=makeContext(),proj=boundaryProjection(19);ctx.pruneForWord=makePruner(proj);
const boards=[],rows=[],physical=independentTails(ctx,w=>boards.push(w.toString()));
for(const [a,n]of [[8,1],[9,16],[10,40],[11,40],[12,24],[13,6],[14,1]]){
  for(let i=0;i<n;i++){
    const proof=fastStats(),before=boards.length;
    const e=enumerateMode(a,21-a,i,n,w=>speedWord(w,19,ctx,proof,undefined,physical.check));
    rows.push({even:a,part:i,parts:n,first:e.first,stop:e.stop,leftWords:e.hits,freeBoards:boards.length-before});
  }
}
boards.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
assert.equal(new Set(boards).size,boards.length);
assert.deepEqual({width:90,population:40,leftPopulation:21,rightPopulation:19,rows,boards},expected);
console.log(JSON.stringify({leftWords:rows.reduce((s,r)=>s+r.leftWords,0),freeBoards:boards.length,projection:proj.report},null,2));
