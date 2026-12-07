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
function afterArchive(h, rows, extraScan) {
  if (!Number.isSafeInteger(h) || h < 2 || h % 2 || h > 22) throw new Error("The supplied archival parent range covers only even widths through 22.");
  const M=10n**BigInt(h), q=10n**BigInt(h/2);
  const threshold=10n**23n;
  const base=rows.map(([n,j])=>({n:BigInt(n),j:BigInt(j),a:triangular(BigInt(n))}));
  const inputs=new Map(base.map(v=>[String(v.a),v]));
  if(base.length!==147 || inputs.size!==147) throw new Error("Archival input size");
  for(const v of base) if(difference(v.a)!==triangular(v.j)) throw new Error("Invalid archived pair");
  const result=[];
  for(const v of base) {
    const p=inputs.get(String(v.a/M));
    if(p && p.a>0n) result.push([p.a,v.a,p.n,v.n,triangular(v.j),v.j].map(String));
  }
  let count=0n, parents=0, positiveRanges=0;
  for(const {n,a} of base) {
    if(n===0n || 2n*(2n*n+1n)>=7n*q) continue;
    parents++;
    const lo0=a*M, hi=(a+1n)*M-1n;
    const lo=lo0>threshold?lo0:threshold;
    if(hi<lo) continue;
    const first0=(isqrt(8n*lo+1n)-1n)/2n;
    const first=first0+(triangular(first0)<lo?1n:0n);
    const last=(isqrt(8n*hi+1n)-1n)/2n;
    if(first<=last) {count+=last-first+1n; positiveRanges++;}
    if(extraScan) {
      for(let m=first,v=triangular(m);m<=last;m++,v+=m) {
        const d=difference(v), j=indexOfTriangle(d);
        if(j!==null) result.push([a,v,n,m,d,j].map(String));
      }
    }
  }
  return {width:h, admissibleParents:parents, nonemptyNewIntervals:positiveRanges, newCandidates:String(count), scannedNewIntervals:extraScan, pairs:result};
}
const fs = require("node:fs");
const indices = JSON.parse(fs.readFileSync(require("node:path").join(__dirname, "w125-index-pairs.json"), "utf8"));
console.log(JSON.stringify(process.argv.slice(2).map(Number).map(h=>afterArchive(h,indices,true)), null, 2));
