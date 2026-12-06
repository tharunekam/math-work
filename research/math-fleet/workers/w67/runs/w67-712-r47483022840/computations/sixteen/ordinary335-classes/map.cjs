'use strict';
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const readline = require('node:readline');
const zlib = require('node:zlib');
const { buildIndex, compactFamily, findClass } = require(process.argv[2]);

const packed = zlib.gunzipSync(fs.readFileSync(process.argv[3]));
assert.equal(packed.length, 958 * 70);
const catalog = [];
for (let i = 0; i < 958; i++) {
  let word = '';
  for (let j = 0; j < 560; j++) word += (packed[70*i + (j>>3)] >> (j&7)) & 1;
  assert.equal(word.replaceAll('0','').length, 335);
  catalog.push(word);
}
const index = buildIndex(16, catalog);
const triples = [];
const positions = new Map();
for (let i=0; i<16; i++) for (let j=i+1; j<16; j++) for (let k=j+1; k<16; k++) {
  positions.set(256*i+16*j+k, triples.length);
  triples.push([i,j,k]);
}
const imageCache = new Map();
function checkPermutation(word, target, permutation) {
  let reindex = imageCache.get(permutation);
  if (!reindex) {
    const p = Array.from(permutation, c => parseInt(c,16));
    assert.deepEqual(p.slice().sort((a,b)=>a-b), Array.from({length:16},(_,i)=>i));
    reindex = triples.map(triple => {
      const [a,b,c] = triple.map(i => p[i]).sort((u,v)=>u-v);
      return positions.get(256*a+16*b+c);
    });
    if (imageCache.size < 4096) imageCache.set(permutation, reindex);
  }
  for (let t=0; t<560; t++) assert.equal(word[t], target[reindex[t]]);
}
async function replay(filename) {
  const counts = new Array(958).fill(0);
  const words = crypto.createHash('sha256');
  const maps = crypto.createHash('sha256');
  let children = 0;
  const lines = readline.createInterface({input:fs.createReadStream(filename), crlfDelay:Infinity});
  for await (const word of lines) {
    assert.match(word,/^[01]{560}$/);
    const m = findClass(index,compactFamily(16,word));
    assert.ok(m, 'Generated child absent from the supplied catalogue at row '+children);
    checkPermutation(word,catalog[m.j],m.pi);
    counts[m.j]++;
    words.update(word+'\n');
    maps.update(m.j+' '+m.pi+'\n');
    children++;
  }
  return {input:path.basename(filename),children,represented:counts.filter(Boolean).length,
          counts,words_sha256:words.digest('hex'),explicit_maps_sha256:maps.digest('hex')};
}
(async () => {
  const results=[];
  for (const filename of process.argv.slice(4)) results.push(await replay(filename));
  console.log(JSON.stringify(results));
})().catch(error=>{console.error(error);process.exitCode=1;});
