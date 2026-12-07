"use strict";
const data = require("./ap3_support_receipt.json");

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}
function obstruction(sites) {
  const positions = new Set(sites);
  const starts = new Map();
  for (const a of sites) for (const b of sites) {
    const d = b-a;
    if (d <= 0 || !positions.has(b+d)) continue;
    if (!starts.has(d)) starts.set(d, new Set());
    starts.get(d).add(a % d);
  }
  const ds = [...starts.keys()].sort((a,b) => a-b);
  if (ds.length !== 10 || sites.reduce(gcd,0) !== 1) throw Error("non-extremal or nonprimitive shape");
  for (const d of ds) for (const e of ds) {
    if (e <= d) continue;
    const g = gcd(d,e);
    const compatible = [...starts.get(d)].some(a =>
      [...starts.get(e)].some(b => (a-b)%g === 0));
    if (!compatible) return {sites, d, e, g,
      residues_d: [...starts.get(d)], residues_e: [...starts.get(e)],
      minStep: ds[0], maxStep: ds[ds.length-1]};
  }
  throw Error("missing certificate");
}
const result = data.extension.primitiveNineMaximizers.map(obstruction);
if (result.length !== 32 || result.some(x => x.maxStep < 7*x.minStep))
  throw Error("incomplete extremal audit");
if (require.main === module) process.stdout.write(JSON.stringify(result,null,2)+"\n");
module.exports = {obstruction};
