import fs from 'node:fs';
import assert from 'node:assert/strict';
function replayCertificate(mat,certificate){
 const coeff=certificate.terms.map(t=>Number(t.coefficient));const factor=(u,x)=>u.length===1?x[u[0]]:x[u[0]]-x[u[1]];
 const scale=Number(certificate.denominator)*(certificate.factors.filter(f=>f.length===2).length%2?-1:1);
 const terms=certificate.terms.map(t=>t.rows.flatMap(a=>t.columns.map(b=>[mat[0][a],mat[0][b],mat[a][b]])));
 let maxAbs=0;for(let code=0;code<4096;code++){const x=Array.from({length:6},(_,i)=>(code>>2*i)&3);let sum=0;
  for(let j=0;j<terms.length;j++){const v=terms[j].map(([a,b,c])=>x[a]+x[b]-(c<0?0:x[c]));const [a,b,c,d,e,f,g,h,i]=v;
    const term=coeff[j]*(a*(e*i-h*f)-b*(d*i-g*f)+c*(d*h-g*e));if(!Number.isSafeInteger(term))throw Error('nonexact summand');sum+=term;if(!Number.isSafeInteger(sum))throw Error('nonexact sum');maxAbs=Math.max(maxAbs,Math.abs(term),Math.abs(sum));}
  const lhs=certificate.factors.reduce((z,f)=>z*factor(f,x),scale);if(sum!==lhs)throw Error('polynomial discrepancy '+code);
 }return {evaluations:4096,summands:terms.length,maxAbsoluteIntermediate:maxAbs};
}

function fromKey(key){const mat=Array.from({length:12},()=>Array(12).fill(-1));let t=0;for(let j=1;j<12;j++)for(let i=0;i<j;i++)mat[i][j]=mat[j][i]=+key[t++];return mat;}

const files = process.argv.slice(2);
assert(files.length > 1);
const pages = files.map(path => JSON.parse(fs.readFileSync(path, 'utf8')));
const first = pages[0].partition;
assert.equal(first.k, 7);
assert.equal(first.graphs.length, 40);
assert.equal(first.totalKeys, 652);
assert.equal(files.length, first.shardCount);
const seen = new Set(), shards = new Set(), shapeCounts = {}, classes = {};
for (const name of first.graphs) shapeCounts[name] = {cores: 0, nodes: 0, completions: 0};
for (const page of pages) {
  const p = page.partition;
  assert.equal(p.k, first.k);
  assert.equal(p.totalKeys, first.totalKeys);
  assert.equal(p.shardCount, first.shardCount);
  assert.deepEqual(p.graphs, first.graphs);
  assert(Number.isInteger(p.shard) && p.shard >= 0 && p.shard < first.shardCount && !shards.has(p.shard));
  shards.add(p.shard);
  for (const j of p.scanned) {
    assert(Number.isInteger(j) && j >= 0 && j < p.totalKeys);
    assert.equal(j % p.shardCount, p.shard);
    assert(!seen.has(j));
    seen.add(j);
  }
  for (const [name, counts] of Object.entries(page.shapeCounts)) {
    assert(shapeCounts[name]);
    for (const key of ['cores', 'nodes', 'completions']) {
      assert(Number.isSafeInteger(counts[key]) && counts[key] >= 0);
      shapeCounts[name][key] += counts[key];
    }
  }
  for (const [word, item] of Object.entries(page.classes)) {
    if (classes[word]) assert.deepEqual(classes[word], item);
    else classes[word] = item;
  }
}
assert.equal(seen.size, first.totalKeys);
const receipts = Object.fromEntries(Object.entries(classes).map(([word, item]) => {
  assert.equal(word.length, 66);
  const matrix = fromKey(word);
  assert.equal(matrix.map((row, i) => row.slice(i + 1).join('')).join(''), item.representative);
  return [word, replayCertificate(matrix, item.certificate)];
}));
console.log(JSON.stringify({shapeCounts, classes, receipts, checkedKeys: seen.size}, null, 2));
