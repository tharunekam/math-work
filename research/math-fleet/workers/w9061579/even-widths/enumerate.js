"use strict";
function isqrt(n) {
  if (n < 0n) throw new RangeError("negative radicand");
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}
function triangular(n) { return n * (n + 1n) / 2n; }
function indexOfTriangle(a) {
  const s = 8n * a + 1n;
  const r = isqrt(s);
  return r * r === s ? (r - 1n) / 2n : null;
}
function difference(a) {
  const s = String(a);
  let v = "";
  for (let i = 1; i < s.length; i++) v += Math.abs(s.charCodeAt(i) - s.charCodeAt(i - 1));
  return BigInt(v || "0");
}
function exactEvenWidth(h) {
  if (!Number.isSafeInteger(h) || h <= 0 || h % 2) throw new RangeError("positive even width required");
  const q = 10n ** BigInt(h / 2), scale = q * q;
  const rows = [];
  let parents = 0n, candidates = 0n;
  for (let n = 1n; 2n * (2n*n + 1n) < 7n*q; n++) {
    const a=triangular(n);
    if (indexOfTriangle(difference(a)) === null) continue;
    parents++;
    const lo=scale*a, hi=lo+scale-1n;
    let m=(isqrt(8n*lo+1n)-1n)/2n;
    if (triangular(m)<lo) m++;
    for (let v=triangular(m); v<=hi; m++,v+=m) {
      candidates++;
      const y = difference(v);
      const j = indexOfTriangle(y);
      if(j!==null) rows.push([a,v,n,m,y,j].map(String));
    }
  }
  return {width:h, admissibleParents:String(parents), childrenChecked:String(candidates), columns:["parent","child","parentIndex","childIndex","childDifference","childDifferenceIndex"], pairs:rows};
}
console.log(JSON.stringify(process.argv.slice(2).map(Number).map(exactEvenWidth), null, 2));
