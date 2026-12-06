/** Recreate the canonical single-file proof from its pinned sources. */
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";

const here=path.dirname(fileURLToPath(import.meta.url));
const config=JSON.parse(fs.readFileSync(path.join(here,"size-and-scope.json"),"utf8"));
const rank="research/math-fleet/workers/w854/rank/";
const file=path.basename(config.target);
const read=(ref,rel)=>execFileSync("git",["show",ref+":"+rank+rel],{encoding:"utf8",maxBuffer:3_000_000});
const old=read(config.ancestor,"meissel/compact/"+file);
const bands=read(config.bounded_bands.revision,"bounded-bands/CompactBands.lean");
const indexed=read(config.indexed_pairs.revision,"meissel/IndexedPairs.lean");
const wheel=read(config.balanced_wheel.revision,"meissel/wheel-primes/balanced/SmallWheel.lean");
function uniqueRegion(source,first,last){
  const start=source.indexOf(first);
  const end=source.indexOf(last,start);
  if(start<0||end<0||source.indexOf(first,start+first.length)>=0)
    throw Error("Ambiguous Lean namespace boundaries: "+first);
  return source.slice(start,end+last.length);
}
const originalCount="(H2TargetRank.primeCount_list ok24301).trans (by decide +kernel)";
if(old.split(originalCount).length!==2) throw Error("Unexpected original count proof");
let next=old;
for(const [newSource,start,end] of [
  [bands,"namespace ForwardRanks854.Bands","end ForwardRanks854.Bands"],
  [wheel,"namespace MSLReuse_ColtonSieve","end WheelTableA10425"],
  [indexed,"namespace W854.IndexedPairs\nopen CompactRank10425Wheel\n\ndef encode","end W854.IndexedPairs"]
]){
  next=next.replace(uniqueRegion(next,start,end),uniqueRegion(newSource,start,end));
}
next=next.replace(originalCount,"(H2TargetRank.primeCount_list ok24301).trans count24301");
const oldStart="verify_correct primes bounds.1 bounds.2 rows start ok";
if(next.split(oldStart).length!==2)throw Error("Ambiguous zero offset");
next=next.replace(oldStart,"verify_correct (o := 0) (c := c) primes bounds.1 bounds.2 rows\n    (by simpa only [Nat.add_zero] using start) ok");
const digest=createHash("sha256").update(next).digest("hex");
if(digest!==config.source_sha256 || Buffer.byteLength(next)!==config.utf8_bytes) throw Error("Hash changed");
if(next!==fs.readFileSync(path.join(here,config.target),"utf8"))throw Error("Committed source differs");
console.log(JSON.stringify({target:config.target,sha256:digest,bytes:Buffer.byteLength(next)}));
