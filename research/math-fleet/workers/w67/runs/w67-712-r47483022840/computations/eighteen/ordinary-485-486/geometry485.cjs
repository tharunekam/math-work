'use strict';
const { readFileSync } = require('node:fs');
const { gunzipSync } = require('node:zlib');
const path = require('node:path');
const assert = require('node:assert/strict');
const { computations18, patterns18 } = require('./verify.cjs');
const C = computations18(), P = patterns18();
const words = C.unpack(gunzipSync(readFileSync(path.join(__dirname,'catalog485.gz'))),18,485,823);
const lines = gunzipSync(readFileSync(process.argv[2] || path.join(__dirname,'485-all-rows.gz'))).toString().trim().split('\n');
const sectors = {}, types = new Set(), good = new Set(), bad = new Set();
let old = -1, model, seen;
for(const line of lines){
    const [id,...rows] = line.split(' ').map(Number);
    assert.equal(rows.length,18);
    if (id !== old) {
        assert(id > old && id < words.length); old = id; model=C.make(words[id],18); seen=new Set();
    }
    assert(!seen.has(line)); seen.add(line);
    const g=P.geometry(model,rows,false);
    const label=[g.complete?'complete':'noncomplete',g.cycles===0?'square-free':'square',g.outside===0?'contained':'extra'].join('/');
    sectors[label]=(sectors[label]||0)+1;types.add(id);
    if (g.complete && g.cycles===0 && g.outside===0) good.add(id);else bad.add(id);
}
assert.equal(types.size,780);
console.log(JSON.stringify({assignments:lines.length,sectors,feasible:types.size,atLeastOneCovered:good.size,allCovered:types.size-bad.size},null,2));
