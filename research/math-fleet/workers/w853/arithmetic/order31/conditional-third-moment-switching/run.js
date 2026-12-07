'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),B='./base/stock';
const stock=require(B+'/loader')({...require(B+'/stock-inputs.json'),'energy-dual-check.js':fs.readFileSync(path.join(__dirname,B,'energy-dual-check.js'),'utf8')});
const rows=require('./base/kernel/gram/covariance/rows.json'),o=stock.get('natural-occupancy-21-36.json').find(r=>r.n===31),as=require(B+'/energy-dual').assign,sw=require('./switch'),cubic=require('./cubic');
const table=n=>Array.from({length:n-1},(_,i)=>sw(n,as,i+1)),T=table(31);assert.deepEqual(T,require('./switch31.json'));const controls=Array.from({length:5},(_,i)=>require('./controls')(i+4,table(i+4)));assert.deepEqual(controls,require('./controls.json'));
const samples=require('./samples.json');for(const v of samples)assert.deepEqual(cubic(o,rows,T,v.pairs,stock.get('tangent').logBounds,v.ratio),v);
console.log(JSON.stringify({controls,samples}));