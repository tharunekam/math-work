import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const [archivePath, witnessPath] = process.argv.slice(2);
const read = p => readFileSync(p);
const sha = x => createHash("sha256").update(x).digest("hex");
const archive = read(archivePath);
const encoded = read(witnessPath);
assert.equal(sha(archive), "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1");
const rows = new Map(archive.toString().trimEnd().split("\n").map(line => {
  const row = line.split(/\s+/).map(Number);
  return [row[0], row];
}));
const lines = encoded.toString().trimEnd().split("\n");
assert.equal(lines.shift(), "m,q,d,start,width");
const lo = 100, hi = 1026, gain = 3;
assert.equal(lines.length, hi-lo+1);
const baseCache = new Map();
const dilatedCache = new Map();

// The three nonprime witnesses use exactly F_11[X]/(X²−10X−4).
// The polynomial coefficients are read back from the archived row.
function extensionOps(p, h) {
  const h0 = h%p, h1 = Math.floor(h/p);
  const mod = x => ((x%p)+p)%p;
  const pair = (a,b) => mod(a) + p*mod(b);
  const split = x => [x%p, Math.floor(x/p)];
  return {
    mul(x,y) {
      const [a,b]=split(x), [c,d]=split(y);
      return pair(a*c+h0*b*d, a*d+b*c+h1*b*d);
    },
    sub(x,y) {
      const [a,b]=split(x), [c,d]=split(y);
      return pair(a-c,b-d);
    }
  };
}
function getBase(q) {
  if (baseCache.has(q)) return baseCache.get(q);
  const [order,p,e,h,t,n,u0,v0] = rows.get(q);
  assert.equal(order, p**e);
  for (let a=2; a*a<=p; ++a) assert.notEqual(p%a,0);
  assert.ok(e===1 && h===0 || q===121 && p===11 && e===2 && h===114);
  const {mul,sub} = e===1
    ? {mul:(x,y)=>(x*y)%p, sub:(x,y)=>(x-y+p)%p}
    : extensionOps(p,h);
  const period = q*q-1;
  let u=u0,v=v0;
  const result=[];
  for (let i=0;i<period;++i) {
    if (u===1) result.push(i);
    [u,v] = [v,sub(mul(t,v),mul(n,u))];
  }
  assert.deepEqual([u,v],[u0,v0]);
  assert.equal(result.length,q);
  baseCache.set(q,result);
  return result;
}
let differences=0,sums=0;
const widths = new Map();
const coordinateHashes = createHash("sha256");
for (let i=0;i<lines.length;++i) {
  const fields=lines[i].split(",").map(Number);
  assert.equal(fields.length,5);
  assert.ok(fields.every(Number.isSafeInteger));
  const [m,q,d,start,width]=fields;
  assert.equal(m,lo+i);
  assert.ok(q>=m && d>0 && start>=0 && start<q);
  const key=q+","+d, mod=q*q-1;
  if (!dilatedCache.has(key)) {
    const v=getBase(q).map(x=>x*d%mod).sort((a,b)=>a-b);
    dilatedCache.set(key,v.concat(v.map(x=>x+mod)));
  }
  const ruler=dilatedCache.get(key);
  const a=ruler.slice(start,start+m).map(x=>x-ruler[start]+1);
  assert.equal(a.length,m);
  assert.equal(a[0],1);
  assert.equal(a.at(-1),width);
  assert.ok(width<=(m-gain)**2);
  for (let j=1;j<m;j++) assert.ok(a[j-1]<a[j]);
  const seenDifference=new Uint8Array(width);
  const seenSum=new Uint8Array(2*width+1);
  for (let j=0;j<m;j++) {
    for (let k=0;k<=j;k++) {
      const sum=a[j]+a[k];
      assert.equal(seenSum[sum],0);
      seenSum[sum]=1;
      if (k<j) {
        const delta=a[j]-a[k];
        assert.equal(seenDifference[delta],0);
        seenDifference[delta]=1;
      }
    }
  }
  differences+=m*(m-1)/2;
  sums+=m*(m+1)/2;
  widths.set(m,width);
  coordinateHashes.update(m+":"+a.join(",")+"\n");
}
const first=(lo-gain)**2, last=(hi-gain+1)**2-1;
for (let n=first;n<=last;++n) {
  const r=Math.floor(Math.sqrt(n));
  assert.ok(r*r<=n && n<(r+1)*(r+1));
  assert.ok(widths.get(r+gain)<=n);
}
console.log(JSON.stringify({archive_sha256:sha(archive),witness_sha256:sha(encoded),
  integer_coordinates_sha256:coordinateHashes.digest("hex"), orders:[lo,hi],gain,
  field_orders:baseCache.size, dilations:dilatedCache.size, rulers:lines.length,
  distinct_positive_differences_checked:differences, distinct_unordered_sums_checked:sums,
  interval:[first,last], interval_lengths:last-first+1, outcome:"passed"},null,2));
