import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { inflateSync } from 'node:zlib';
import { createHash } from 'node:crypto';

const inflate = data => inflateSync(Buffer.from(data, 'base64'));
const sha256 = data => createHash('sha256').update(data).digest('hex');

const folder = dirname(fileURLToPath(import.meta.url));
const read = name => JSON.parse(readFileSync(join(folder, name)));
const N = 2187;
const F = 3481;
const bit = (data, i) => Boolean(data[i >> 3] & (1 << (i & 7)));

function add(x, y) {
  return x || y ? (x + y) % 3 + 3 * add(Math.floor(x / 3), Math.floor(y / 3)) : 0;
}

const neg = Array.from({length: N}, (_, x) => add(x, x));
const sub = (x, y) => add(x, neg[y]);
const rep = x => Math.min(x, neg[x]);
const axes = (x, y, z) => [...new Set([rep(sub(x, y)), rep(sub(x, z)), rep(sub(y, z))])];

function nativeTable(catalogue) {
  const D = new Int16Array(N).fill(-1);
  D[1] = D[2] = 0;
  for (const triangle of catalogue.specification) {
    const X = triangle.map((j, i) => 3 * catalogue.rows[j].reduce((a, b) => 3*a+b, 0)
      + (catalogue.phases[j] + Number(i === 2)) % 3);
    const t = add(X[0], add(X[1], X[2]));
    for (const x of X) for (const y of X) if (x !== y) {
      const d = sub(x, y);
      assert(D[d] < 0 || D[d] === t);
      D[d] = t;
    }
  }
  assert.equal(D.filter(t => t >= 0).length, 218);
  return D;
}

// labels are the canonical 26,594-edge group labels from export-shared-pair-groups.py.
export function replay(labels, signed, proof, report, read) {
  assert.equal(sha256(new Uint8Array(labels.buffer, labels.byteOffset, labels.byteLength)),
    'af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc');
  assert.equal(sha256(signed), '76e192814f7531280ebd228d747f337f0243847c3cb3023fd35cbeaebeb73c8b');
  const fragmentBytes = inflate(read('nonvector-fragments.json').data);
  assert.equal(sha256(fragmentBytes), 'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
  const X = JSON.parse(Buffer.from(fragmentBytes)).map(record => record[1]);
  const D = nativeTable(read('direct-census.json').sample_record);
  const ns = new Set([...read('nonvector-forbidden-sums.json').nonshort_inputs_including_native_arms,
    443, 326, 1058, 484, 52]);
  for (let d = 1; d < N; d++) {
    if (bit(signed, d*N)) ns.add(d);
    if (D[d] > 0) { ns.add(rep(d)); ns.add(rep(D[d])); }
  }
  function impossible(dirs, t) {
    return (t > 0 && D[rep(t)] === 0) ||
      dirs.some(d => bit(signed, d*N+t) || (D[d] >= 0 && D[d] !== t) || (t === 0 && ns.has(d)));
  }
  const st = new Uint8Array(N*F);
  const first = read('general-pair-exteriors.json');
  const early = inflate(first.bitmask_zlib_base64);
  assert.equal(sha256(early), first.bitmask_sha256);
  for (let i = 0; i < labels.length; i++) if (bit(early, i)) st[labels[i]] = 2;
  const second = read('general-pairs-second-census.json');
  const third = read('general-pairs-third-census.json');
  for (const records of [second.shared_condition_obstructions, second.plane_identity_obstructions,
    third.conditional_shared_line_rejections, third.affine_and_native_rejections]) {
    for (const [group] of records) st[labels[group]] = 2;
  }
  for (const [f, points] of X.entries()) for (const x of points) {
    const group = labels[N*f+x];
    assert.notEqual(st[group], 2);
    st[group] = 1;
  }
  function root(c) {
    while (labels[c] !== c) { labels[c] = labels[labels[c]]; c = labels[c]; }
    return c;
  }
  for (const row of read('universal-shared-pair-equalities.json').events) {
    const [rule,d,f,x,h,y,side,u,side2,v] = row;
    assert.equal(rule,'E');
    assert(X[f].includes(x) && X[f].includes(add(x,d)) && X[h].includes(y) && X[h].includes(add(y,d)));
    const s = sub(x,y);
    function transferred(which, z) {
      const anchor = which ? y : x;
      assert(X[which ? h : f].includes(z));
      assert.equal(new Set([anchor,add(anchor,d),z]).size,3);
      assert(impossible(axes(anchor,add(anchor,d),z),add(anchor,add(add(anchor,d),z))));
      return root(labels[which ? f*N+add(z,s) : h*N+sub(z,s)]);
    }
    const a = transferred(side,u), b = transferred(side2,v);
    assert.notEqual(a,b);
    const state = st[a] | st[b];
    assert.notEqual(state,3);
    labels[Math.max(a,b)] = Math.min(a,b);
    st[Math.min(a,b)] = state;
  }
  for (let i = 0; i < labels.length; i++) labels[i] = root(i);
  assert.equal(sha256(new Uint8Array(labels.buffer,labels.byteOffset,labels.byteLength)),
    '00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981');
  const extra = new Set();
  for (const [c,f,h,s,side,p,n,...T] of proof.hypothetical_class_separations) {
    assert.equal(labels[c],c); assert.equal(st[c],0);
    assert.equal(T.length,n); assert.equal(new Set(T).size,n);
    const mandatory = (i,z) => labels[i*N+z] === c || st[labels[i*N+z]] === 1;
    assert(T.every(z => mandatory(f,z) && mandatory(h,sub(z,s))));
    assert(n === 4 || (n === 3 && impossible(axes(...T),add(T[0],add(T[1],T[2])))));
    if (side === 2) { assert(f === h && s !== 0 && p === rep(s) && ns.has(p)); }
    else if (side === 0) { assert(mandatory(f,p) && st[labels[h*N+sub(p,s)]] === 2); }
    else { assert(side === 1 && mandatory(h,p) && st[labels[f*N+add(p,s)]] === 2); }
    st[c] = 2; extra.add(c);
  }
  const delta = new Uint8Array(signed.length);
  for (const [d,t,f,x,y,z] of report.new_witnesses) {
    assert(X[f].includes(x) && X[f].includes(y) && new Set([x,y,z]).size === 3);
    assert(extra.has(labels[f*N+z]));
    const dirs = axes(x,y,z);
    assert.equal(d,Math.min(...dirs)); assert.equal(t,add(x,add(y,z)));
    assert.equal(dirs.length,t === 0 ? 1 : 3); assert(!impossible(dirs,t));
    for (const a of dirs) {
      const k = a*N+t;
      assert(!bit(delta,k)); delta[k >> 3] |= 1 << (k & 7);
    }
  }
  assert.equal(sha256(delta),report.bitmask_sha256);
  assert.equal(sha256(inflate(report.bitmask_zlib_base64)),report.bitmask_sha256);
  const combined = signed.map((v,i) => v | delta[i]);
  assert.equal(sha256(combined),report.combined_sha256);
  const pop = Uint8Array.from({length:256},(_,v) => v.toString(2).replaceAll('0','').length);
  assert.equal(combined.reduce((n,v) => n+pop[v],0),report.combined_cells);
  let extraCoordinates = 0;
  for (const c of labels) if (extra.has(c)) extraCoordinates++;
  assert.equal(extraCoordinates,report.new_exterior_cells);
  return {class_obstructions:extra.size, extra_point_exteriors:extraCoordinates,
    new_signed_families:report.new_witnesses.length, combined_signed_cells:report.combined_cells};
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  const [groupsPath,signedPath,proofPath,maskPath] = process.argv.slice(2);
  if (!maskPath) throw Error('Usage: node verify-conditional-exterior-sums.mjs canonical-groups.bin signed-616594.bin proof.json mask.json');
  const b = readFileSync(groupsPath);
  const labels = new Uint32Array(b.buffer,b.byteOffset,b.length / 4);
  console.log(JSON.stringify(replay(labels,readFileSync(signedPath),JSON.parse(readFileSync(proofPath)),
    JSON.parse(readFileSync(maskPath)),read)));
}
