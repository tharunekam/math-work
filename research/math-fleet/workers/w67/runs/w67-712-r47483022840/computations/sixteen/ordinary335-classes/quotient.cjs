'use strict';
const fs = require('node:fs');
const zlib = require('node:zlib');
const readline = require('node:readline');
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const { compactFamily, findClass } = require(process.argv[2]);
const n = Number(process.argv[3]);
const edgeCount = Number(process.argv[4]);
const output = process.argv[5];
const index = {reps:[],dict:new Map()};
const triples = [];
const indices = new Map();
for (let a=0;a<n;a++) for (let b=a+1;b<n;b++) for (let c=b+1;c<n;c++) {
  indices.set(256*a+16*b+c,triples.length);
  triples.push([a,b,c]);
}
function verifyMap(word,target,key) {
  const p = Array.from(key,c=>parseInt(c,16));
  assert.deepEqual(p.slice().sort((a,b)=>a-b),Array.from({length:n},(_,i)=>i));
  for (let i=0;i<triples.length;i++) {
    const [a,b,c] = triples[i].map(j=>p[j]).sort((u,v)=>u-v);
    assert.equal(word[i],target[indices.get(256*a+16*b+c)]);
  }
}
async function main() {
  let seen=0;
  const inputHash=crypto.createHash('sha256'),mapHash=crypto.createHash('sha256');
  for (const path of process.argv.slice(6)) {
    let stream=fs.createReadStream(path);
    if (path.endsWith('.gz')) stream=stream.pipe(zlib.createGunzip());
    for await (const word of readline.createInterface({input:stream,crlfDelay:Infinity})) {
      assert.equal(word.length,triples.length);
      assert.equal(word.replaceAll('0','').length,edgeCount);
      const graph=compactFamily(n,word);
      let map=findClass(index,graph);
      if (map) {
        verifyMap(word,index.reps[map.j].word,map.pi);
      } else {
        const id=index.reps.length;
        index.reps.push(graph);
        if (!index.dict.has(graph.key)) index.dict.set(graph.key,[]);
        index.dict.get(graph.key).push(id);
        map={j:id,pi:Array.from({length:n},(_,i)=>i.toString(16)).join('')};
      }
      inputHash.update(word+'\n');
      mapHash.update(map.j+' '+map.pi+'\n');
      seen++;
    }
  }
  const words=index.reps.map(g=>g.word+'\n').join('');
  fs.writeFileSync(output,words);
  console.log(JSON.stringify({order:n,edges:edgeCount,children:seen,ordinary_types:index.reps.length,
    input_sha256:inputHash.digest('hex'),explicit_maps_sha256:mapHash.digest('hex'),
    representatives_sha256:crypto.createHash('sha256').update(words).digest('hex')}));
}
main().catch(e=>{console.error(e);process.exitCode=1;});
