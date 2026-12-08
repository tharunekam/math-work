// Check every integer polynomial identity in the public six-colour Gram corpus.
// Exponents are encoded as base-(D+1) integers, where D bounds every term degree
// of either side. Monomial multiplication consequently adds keys without carries.
// Coefficients use arbitrary-precision integers. Node 24 exposes the original
// JSON token when a coefficient is too large for binary64.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {createReadStream} from "node:fs";
import {createGunzip} from "node:zlib";
import {createInterface} from "node:readline";

const sources = {
  "level5.jsonl": ["d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a", 272],
  "level6.jsonl.gz": ["64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab", 517001],
  "level7.jsonl.gz": ["c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3", 10065]
};
function nat(x) { assert.ok(Number.isSafeInteger(x) && x >= 0); return x; }
function integer(value) {
  if (typeof value === "bigint") return value;
  assert.ok(Number.isSafeInteger(value));
  return BigInt(value);
}
function put(poly, key, value) {
  const v = (poly.get(key) ?? 0n) + integer(value);
  if (v) poly.set(key, v); else poly.delete(key);
}
function check(record) {
  const {n, pattern, scale, product, terms} = record;
  nat(n); assert.equal(pattern.length, n*(n-1)/2);
  const k = Math.max(...pattern) + 1;
  assert.ok(k >= 1 && k <= 6 && new Set(pattern).size === k);
  for (const c of pattern) nat(c);
  assert.notEqual(integer(scale), 0n);

  let degree = product.reduce((sum,[,e]) => sum + nat(e), 0);
  for (const [, , , rows] of terms) for (const [coeff,exps] of rows) {
    integer(coeff); assert.equal(exps.length,k);
    degree = Math.max(degree, 3 + exps.reduce((s,e) => s + nat(e),0));
  }
  const base = Math.max(2, degree+1);
  assert.ok(Number.isSafeInteger(base**k));
  const vars = Array.from({length:k},(_,i) => base**i);
  const edge = Array.from({length:n},() => Array(n).fill(-1));
  let p = 0;
  for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) edge[i][j]=edge[j][i]=vars[pattern[p++]];

  let left = new Map([[0,integer(scale)]]);
  for(const [f,e] of product) {
    assert.ok(e>0 && (f.length===1 || (f.length===2 && f[0]!==f[1])));
    for(const c of f) assert.ok(nat(c)<k);
    for(let i=0;i<e;i++) {
      const out = new Map();
      for(const [pow,coeff] of left){
        put(out, pow+vars[f[0]], coeff);
        if (f.length===2) put(out, pow+vars[f[1]], -coeff);
      }
      left = out;
    }
  }
  const residue = new Map(left);
  const perms = [[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[2,1,0,-1],[1,0,2,-1]];
  for(const [b,rows,cols,weights] of terms) {
    assert.ok(nat(b)<n);
    for(const three of [rows,cols]){
      assert.ok(three.length===3 && new Set(three).size===3);
      for(const z of three) assert.ok(nat(z)<n && z!==b);
    }
    function gram(i,j) {
      return i===j ? [[edge[b][i],2]] : [[edge[b][i],1],[edge[b][j],1],[edge[i][j],-1]];
    }
    const entries = rows.map(i => cols.map(j => gram(i,j)));
    const det = new Map();
    for(const [i,j,l,sign] of perms)
      for(const [u,a] of entries[0][i]) for(const [v,c] of entries[1][j])
        for(const [w,e] of entries[2][l]) put(det,u+v+w,sign*a*c*e);
    for(const [coeff,exps] of weights) {
      const exp = exps.reduce((v,e,i) => v + e*vars[i],0);
      for(const [d,a] of det) put(residue,exp+d,-integer(coeff)*a);
    }
  }
  assert.equal(residue.size,0,"nonzero residual polynomial");
}
async function run(file) {
  const name = file.split(/[\\/]/).at(-1);
  assert.ok(Object.hasOwn(sources,name),"unrecognized release asset");
  const [digest, expected] = sources[name];
  const hash = createHash("sha256");
  for await(const chunk of createReadStream(file)) hash.update(chunk);
  assert.equal(hash.digest("hex"),digest);
  const source = createReadStream(file);
  const stream = file.endsWith(".gz") ? source.pipe(createGunzip()) : source;
  let total=0;
  const byPoints = {};
  for await(const line of createInterface({input:stream,crlfDelay:Infinity})) {
    if (!line.trim()) continue;
    const row = /\d{16}/.test(line) ? JSON.parse(line, (key, value, context) =>
      typeof value === "number" && !Number.isSafeInteger(value) ? BigInt(context.source) : value)
      : JSON.parse(line);
    check(row); total++;
    byPoints[row.n]=(byPoints[row.n]??0)+1;
    if(total%25000===0) process.stderr.write(name+" "+total+" identities\n");
  }
  assert.equal(total,expected);
  console.log(JSON.stringify({name,sha256:digest,certificates:total,byPoints}));
}
for(const path of process.argv.slice(2)) await run(path);
