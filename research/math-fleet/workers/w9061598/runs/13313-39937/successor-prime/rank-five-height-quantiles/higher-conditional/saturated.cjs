"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {rows, g75, raiseBand, immediateBand} = require("./replay.cjs");
const {firstAtCap, sparseOrbit, scalar, quadratic, gcd, record, named, universe}
  = require("./exclude-large-residual.cjs");

function abundanceUpper(low, bits, end) {
  const floor = 1n << BigInt(bits - 2);
  const r = floor + (13313n - floor % 39936n + 39936n) % 39936n;
  const cutoff = (1n << BigInt(end)) - 1n;
  const fixed = 1n << 400n, spare = (1n << 163n) - 1n;
  let top = 4194304n, bottom = 4196191n;
  for (const q of low.map(BigInt)) {
    top *= q + 1n;
    bottom *= q;
  }
  const roots = [];
  for (let d = 4n; d*r - 1n < cutoff; d *= 4n) {
    roots.push(d*r - 1n);
  }
  const high = 32 - low.length - 1 - roots.length;
  if (high < 0 || end > bits + 5) throw Error("unsupported window");
  top *= (fixed+1n)**5n * (r*r+1n) * (spare+1n) * (cutoff+1n)**BigInt(high);
  bottom *= fixed**5n * r*r * spare * cutoff**BigInt(high);
  for (const q of roots) { top *= q+1n; bottom *= q; }
  return {possible:top>=bottom, directRoots:roots.map(String),
    differenceBits:(top>=bottom?top-bottom:bottom-top).toString(2).length};
}

function powerMod(base, exp, mod) {
  let value = 1n;
  while (exp) {
    if (exp & 1n) value = value*base%mod;
    base = base*base%mod;
    exp >>= 1n;
  }
  return value;
}

function derive(bits=73) {
  const heights = [66,69,75,75,75,75,75,163];
  const short = rows.filter(v=>v.low.length < 21);
  const floor = 1n << BigInt(bits-2);
  const roots = firstAtCap(g75, short, 69, bits, heights, floor, 350000, 21);
  const small = raiseBand(g75, short, 69, bits, heights, floor, 350000, 20);
  if ([...roots,...small].some(x=>x.aborted)) throw Error("incomplete prefix search");
  const prefixes = new Map();
  for (const row of rows) {
    if (row.low.length >= 21) {
      const prefix = row.low.slice(0,21);
      prefixes.set(prefix.join(","), prefix);
    }
  }
  for (const root of roots) for (const tail of root.witnesses) {
    const v = [...short[root.input].low, ...tail];
    assert.equal(v.length,21);
    prefixes.set(v.join(","), v);
  }
  const labels = new Set([...prefixes.values()].flat());
  const prefixNames = labels.size;
  const strict = [];
  for (const root of small) for (const tail of root.witnesses) {
    const low = [...short[root.input].low, ...tail];
    assert.equal(low.length,20);
    low.forEach(q=>labels.add(q));
    const checks = [];
    const options = [];
    let end = bits;
    do {
      ++end;
      if (end > bits+5) throw Error("surviving saturated row");
      checks.push(abundanceUpper(low,bits,end));
    } while(checks.at(-1).possible);
    for (let b=bits; b<end; ++b) {
      const band = immediateBand(low,g75,b);
      for (const candidate of band.candidates) labels.add(candidate.q);
      options.push({bits:b,candidates:band.candidates,tests:band.tests});
    }
    strict.push({parent:root.input,low,end,checks,options});
  }
  const known = new Set([...universe,...named]);
  const extra = [...labels].filter(q=>!known.has(q)).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const exponent = extra.reduce((s,q)=>s*BigInt(q),1n)**16n;
  const fixed = record.fixed.map(v=>{
    const n=(BigInt(v.base)**64n+1n)/2n;
    assert(BigInt(extra[0])**16n>n+1n);
    const t=BigInt(v.trace), u=scalar(t,exponent,n);
    assert.equal(u,quadratic(t,exponent,n));
    assert.equal(gcd(u-2n,n),1n);
    return {base:v.base,trace:String(u)};
  });
  const variable = sparseOrbit(named,[...universe,...extra]);
  assert.deepEqual(variable.fixedGcd,["1","1","1"]);
  assert(variable.variables.every(v=>v.small.every(s=>s.larger||s.remainingBits>1)));
  const orders = [];
  for (const [i,v] of variable.variables.entries()) {
    const base=BigInt(v.base);
    for (const s of extra) {
      const q=BigInt(s); let x=q-1n,w=0;
      while (!(x & 1n)) { x>>=1n; ++w; }
      let tested=0;
      for(let e=[3,8][i]; e<w; ++e) {
        assert.notEqual(powerMod(base,1n<<BigInt(e),q),q-1n);
        ++tested;
      }
      orders.push({base:v.base,q:s,twos:w,tested});
    }
  }
  return {bits,rStrictUpper:String(floor),full69:rows.length,short69:short.length,
    prefixCount:prefixes.size,prefixNames,names:labels.size,extra,
    complete20:strict,orders,fixed,variable,extensionBits:exponent.toString(2).length};
}

if (require.main===module) {
  const calculated=derive();
  const target=path.join(__dirname,"saturated-r71.json");
  if (process.argv.includes("--emit")) process.stdout.write(JSON.stringify(calculated)+"\n");
  else {
    assert.deepEqual(calculated,JSON.parse(fs.readFileSync(target,"utf8")));
    console.log("E1052_SATURATED_RESIDUAL_UPPER",calculated.rStrictUpper,
      "rows",calculated.complete20.length,"first21",calculated.prefixCount);
  }
}
module.exports={derive,abundanceUpper};
