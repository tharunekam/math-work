'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const dir = process.argv[2] || __dirname;
const read = name => JSON.parse(fs.readFileSync(path.join(dir,name),'utf8'));
const one = read('rank21-1111-ninth-568.json');
const nested = read('rank21-4539-nested.json');
const rest = read('rank21-4539-seed-nine-siblings.json');
const price = [5284,4913];

/** Reconstruct the next-rank list by directly enumerating every unordered
 * triple, independently of the moving signed-sum search. */
function directChildren(row) {
  const cap = Math.floor((price[0]*(row.length+1)**3-1)/price[1]);
  const children = [];
  for (let x=row.at(-1)+1; x<=cap; x++) {
    const trial=[...row,x], sums=new Set();
    let valid=true;
    for (let i=0;i<trial.length&&valid;i++) {
      for (let j=0;j<=i&&valid;j++) for (let k=0;k<=j;k++) {
        const sum=trial[i]+trial[j]+trial[k];
        if (sums.has(sum)) { valid=false; break; }
        sums.add(sum);
      }
    }
    if (valid) children.push(x);
  }
  return children;
}

function audit(row, records) {
  assert.deepEqual([...records.map(r=>r.x)].sort((a,b)=>a-b),directChildren(row));
  assert(records.every(r=>r.best===null && JSON.stringify(r.price)===JSON.stringify(price)));
  return {prefix:row,children:records.length,nodes:records.reduce((s,r)=>s+r.nodes,0),
    single_filter_candidates:records.reduce((s,r)=>s+r.one,0),strict_witnesses:0};
}

assert.deepEqual(one.rootCutoff,price);
assert.deepEqual(rest.strict_price,price);
assert.deepEqual(rest.price,price);
assert.equal(rest.best,null);
const branch=nested.results.find(r=>r.seed.length===10);
assert.deepEqual(branch.seed,[...rest.prefix,rest.omitted_child]);
assert.deepEqual(branch.cutoff,price);
const a=audit(one.seed,one.completed.map(r=>({x:r.tenth, nodes:r.nodes,one:r.oneAllowed,
  price:r.price,best:r.witness})));
const b=audit(rest.prefix,[...rest.completed.map(([x,nodes,one])=>({x,nodes,one,price:rest.price,best:rest.best})),
  {x:rest.omitted_child,nodes:branch.nodes,one:branch.oneAllowed,price:branch.price,best:branch.best}]);
assert.deepEqual([a.children,a.nodes,a.single_filter_candidates],[110,76381528,83029057]);
assert.deepEqual([b.children,b.nodes,b.single_filter_candidates],[71,33393517,36357226]);
console.log(JSON.stringify([a,b],null,2));
