'use strict';
const path = require('path');
const crypto = require('crypto');
const fs = require('fs');
const assert = require('assert/strict');
const [baseArg, patchArg, orderArg, reportArg] = process.argv.slice(2);
const base = path.resolve(baseArg), patch = path.resolve(patchArg), n = Number(orderArg);
assert([70, 80, 90].includes(n));
const requireBase = p => require(path.join(base, p));
const profile = requireBase('natural-profile/profile.json');
const referenceName = n===90 ? 'cutoff-90-normal-entry.json' : `cutoff-${n}.json`;
const reference = requireBase(referenceName);
const shapeSource = require(path.join(patch, 'interpolation-shape.js'));
const digest = x => crypto.createHash('sha256').update(x).digest('hex');
const fileSHA = p => digest(fs.readFileSync(p));
const used = new Map();
const shape = {verify(p, first, cap) {
  assert.equal(p, profile);
  assert.equal(first, n);
  if (!used.has(cap)) used.set(cap, shapeSource.verify(p, first, cap));
  return used.get(cap);
}};
const checks = {};
function record(key, result) {
  assert.deepEqual(result, reference[key], 'value difference for '+key);
  checks[key] = digest(JSON.stringify(result));
  console.error(n+' '+key+' '+checks[key]);
}
for (const [key, z] of [['natural', 0], ['smallShape', 45], ['mediumShape', 150]])
  record(key, shape.verify(profile, n, z));
for (const key of ['block','capacity'])
  record(key, requireBase(`cutoff-${n}-${key}.js`).verify(profile, shape));
const result = {orders:[n,n+9],reference:referenceName,
 referenceSHA256:fileSHA(path.join(base,referenceName)),
 shapeSHA256:fileSHA(path.join(patch,'interpolation-shape.js')),
 geometryCaps:[...used.keys()].sort((a,b)=>a-b),equalToHistorical:checks};
fs.writeFileSync(reportArg, JSON.stringify(result,null,2)+'\n');
