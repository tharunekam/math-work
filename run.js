'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),assert=require('node:assert/strict'),source=require('./original/receipt.json'),record=require('./result.json');
if(process.argv.includes('--full-inputs')){const z=require('./original/port/corrected/input/run').inputs();assert.deepEqual(z.b.inputs(),z.p);}
cp.execFileSync(process.execPath,['run.js'],{cwd:path.join(__dirname,'original'),stdio:'inherit'});
const low=Math.min(...source.prices);assert.equal(source.order,46);assert.equal(source.L,42);assert.deepEqual(source.range,[0,711643]);assert.equal(source.prices.length,17);assert.ok(source.prices.every(c=>BigInt(c)*100000n>1193503045604n));
assert.equal(record.closed,true);assert.equal(record.n,46);assert.equal(record.L,42);assert.equal(record.end,711643);assert.equal(record.minimum,low);assert.equal(record.missing,0);assert.deepEqual(record.cells,[[0,711643,low,-1,true]]);console.log(JSON.stringify(record));
