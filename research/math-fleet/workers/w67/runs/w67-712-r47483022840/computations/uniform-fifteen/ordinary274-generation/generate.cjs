'use strict';
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const assert = require('node:assert/strict');
const {family, audit, packedLink, unpackChild, buildIndex, compactFamily, findClass, explicitMap} = require('./source.cjs');

const readWords = name => readFileSync(join(__dirname,name),'ascii').trim().split(/\s+/);
const parents = readWords('ordinary220.txt');
const targets = readWords('ordinary274.txt');
assert.equal(parents.length,286);
assert.equal(targets.length,280);
const index = buildIndex(15,targets);
const start = Number(process.argv[2] ?? 0);
const end = Number(process.argv[3] ?? parents.length);
assert(Number.isInteger(start) && Number.isInteger(end) && start>=0 && end<=parents.length && start<end);
for (let i=start; i<end; ++i) {
  const parent = family(14,parents[i]);
  audit(parent,Array(14).fill(0));
  assert.equal(parent.e,220);
  const links = packedLink(parent,274);
  assert.equal(new Set(links.omissions).size,links.omissions.length);
  const extensions=[];
  for (const omission of links.omissions) {
    const word = unpackChild(parent,omission);
    const child = family(15,word);
    audit(child,Array(15).fill(0));
    assert.equal(child.e,274);
    const found = findClass(index,compactFamily(15,word));
    assert(found,'missing catalogue representative for parent '+i);
    assert(explicitMap(parent,omission,targets[found.j],found.pi));
    extensions.push({omission,representative:found.j,permutation:found.pi});
  }
  process.stdout.write(JSON.stringify({i,nodes:links.nodes,extensions})+'\n');
}
