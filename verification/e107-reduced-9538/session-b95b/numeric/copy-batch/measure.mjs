// Usage: node measure.mjs path/to/all.json path/to/pinned/proof.lean
import {readFileSync} from "node:fs";
import {deepStrictEqual,strict as assert} from "node:assert";
import {createHash} from "node:crypto";
import {packLZ,unpackLZ} from "./lz.mjs";

const rows=JSON.parse(readFileSync(process.argv[2],"utf8"));
const source=readFileSync(process.argv[3],"utf8");
const sha=t=>createHash('sha256').update(t).digest('hex');
assert.equal(sha(source),"19b2e597fd1218a13de26c5414e6a6bebcc30d0552c229e07403411889816335");
const mask=BigInt(source.match(/compactCaseMask : Nat := (0x[0-9a-f]+)/)[1]);
const split=new Set([...source.slice(source.indexOf("private def splitHints"),source.indexOf("private def complete")).matchAll(/\| (\d+) => some \(/g)].map(x=>+x[1]));
const compact=i=>Boolean(mask>>BigInt(i)&1n);
assert.equal(rows.length,990);
assert.equal(rows.filter(r=>compact(r.index)).length,101);
assert.equal(split.size,42);
assert(![...split].some(compact));

function splitAt(weights, cap) {
  const groups = [];
  let start = 0, sum = 0;
  for (let i = 0; i < weights.length; i++) {
    if (weights[i] > cap) return null;
    if (sum + weights[i] > cap) {
      groups.push([start,i,sum]);
      start = i;
      sum = 0;
    }
    sum += weights[i];
  }
  groups.push([start,weights.length,sum]);
  return groups;
}

function distribution(weights, includeRanges = false) {
  const total = weights.reduce((s,n) => s+n, 0), largest = Math.max(...weights);
  let lo = Math.max(largest, Math.ceil(total / 32)), hi = total;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (splitAt(weights, mid).length <= 32) hi = mid;
    else lo = mid + 1;
  }
  const ranges = splitAt(weights, lo);
  if (ranges.length !== 32 || (splitAt(weights, lo - 1)?.length ?? Infinity) <= 32)
    throw Error("wrong minimax boundary");
  const equal = Array.from({length:32}, (_,k) => {
    const start = Math.floor(k * weights.length / 32), end = Math.floor((k + 1) * weights.length / 32);
    return [start,end,weights.slice(start,end).reduce((s,n) => s+n, 0)];
  });
  return {
    total, worst_case: [weights.indexOf(largest),largest], optimal_max_32: lo,
    equal_count_worst: equal.reduce((a,b) => a[2] > b[2] ? a : b),
    min_ranges_at_229270: splitAt(weights,229270)?.length ?? null,
    min_ranges_at_224000: splitAt(weights,224000)?.length ?? null,
    ...(includeRanges ? {optimal_ranges: ranges} : {})
  };
}


const sample=[], sizes=[], weights=[];
let events=0, references=0;
for (const [i,r] of rows.entries()) {
  assert.equal(i,r.index);
  const packet=packLZ(r.parents);
  deepStrictEqual(unpackLZ(packet),r.parents);
  const text=JSON.stringify(packet.match(/.{1,32}/g));
  const branch="  | "+i+" => "+text+"\n";
  const refs=r.parents.reduce((n,a)=>n+a.length,0);
  events+=r.parents.length; references+=refs;
  sizes.push(packet.length); weights.push(Buffer.byteLength(branch));
  if (!compact(i) && !split.has(i) && (refs<=300 || i===10)) {
    const file="Copy"+i+".lean";
    const lean=readFileSync(new URL(file,import.meta.url),"utf8");
    assert(lean.includes("private def packet"+i+" : List String := "+text+"\n"));
    assert(lean.includes("certified "+i+" "+JSON.stringify(r.units)+" packet"+i+" (by decide +kernel) (by decide +kernel)"));
    sample.push({index:i,word:r.word,events:r.parents.length,references:refs,bytes:packet.length,
      packet_sha256:sha(packet),source_sha256:sha(lean)});
  }
}
assert.equal(sample.length,33);
const estimate=distribution(weights,true);
console.log(JSON.stringify({scope:"Offline packing and identity checks only; see separate Lean receipt.",pinned_source_sha256:sha(source),
  roundtrips:rows.length,events,references,payload:distribution(sizes),branches_32_byte_strings:estimate,
  model:{estimated_common:283745,estimated_room_before_decoder_and_wrappers:524288-283745-estimate.optimal_max_32,
  caveat:"Not an elaborated submission. Requires a separate decomposition and proof. Ranges are half-open; third field is branch bytes."},
  sample},null,2));
