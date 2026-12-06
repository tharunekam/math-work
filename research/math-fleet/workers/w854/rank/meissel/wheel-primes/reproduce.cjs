"use strict";
function specialize(text, helper) {
  const marker = "private def intervalDivisors (limit : Nat) : List Nat :=\n  smallDivisors.filter";
  if (text.split(marker).length !== 2) throw Error("Missing unique canonical divisor filter");
  const result = text.replace(marker, helper + marker.replace("smallDivisors.filter", "(divisorsFor limit).filter"))
    .replace("p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧", "p ∈ intervalDivisors limit ↔ p ∈ divisorsFor limit ∧")
    .replace("⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩", "⟨prime_mem_divisorsFor hp hmin (hs.trans_lt hn), hs.trans_lt hn⟩")
    .replace("obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1", "have hp := divisorsFor_two (mem_intervalDivisors.mp hp).1")
    .replace("(mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1", "(divisorsFor_two (mem_intervalDivisors.mp hp).1)");
  if (result.includes("mem_smallDivisors.mp (mem_intervalDivisors") ||
      !result.includes("prime_mem_divisorsFor hp hmin (hs.trans_lt hn)")) throw Error("Missing membership transport");
  return result;
}

function comparePrimes(tableSource, fullDivisors, shortDivisors, digest) {
  const words = [...tableSource.split("private def packet (i : ℕ) : ℕ :=",2)[1].split("\n",1)[0].matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
  if (words.length !== 93) throw Error("Expected 93 original certified packets");
  const all = new Uint8Array(714241).fill(1);
  all[0]=0; all[1]=0;
  for (let d=2; d*d<all.length; d++) if (all[d]) for(let k=d*d;k<all.length;k+=d) all[k]=0;
  const weights = [1,7,11,13,17,19,23,29];
  function mask(start,length,divisors) {
    let r=0n, applied=0;
    for (const p of divisors) if (p*p<start+length) {
      applied++;
      const step=BigInt(p),phase=(p-start%p)%p,multiples=BigInt(Math.floor(length/p)+1);
      const progression=(((1n<<(step*multiples))-1n)/((1n<<step)-1n))<<BigInt(phase);
      r|= progression ^ (start<=p && p<start+length ? 1n<<BigInt(p-start) : 0n);
    }
    const box=(1n<<BigInt(length))-1n;
    return {bits:box^(box&r),applied};
  }
  const packets=[];
  for (let i=0;i<93;i++) {
    const start=7680*i+1, length=7680;
    const from=start===1?2:start, len=start===1?7679:length;
    const o=mask(from,len,fullDivisors), s=mask(from,len,shortDivisors);
    const scaled=v=>start===1?v<<1n:v;
    let archived=i===0?22n:0n, independent=0n;
    for (let j=0;j<2048;j++) if (((words[i]>>BigInt(j))&1n)!==0n) {
      archived|=1n<<BigInt(30*Math.floor(j/8)+weights[j%8]-1);
    }
    for(let j=0;j<length;j++) if (all[start+j]) independent|=1n<<BigInt(j);
    if (scaled(o.bits)!==archived || scaled(s.bits)!==archived || independent!==archived) throw Error("Packet mismatch "+i);
    packets.push({i,start,end:start+length-1,baseline_divisors:o.applied,short_divisors:s.applied,
                  prime_count:Array.from(all.subarray(start,start+length)).reduce((a,b)=>a+b,0),
                  mask_hex_sha256:digest(archived.toString(16))});
  }
  return {packets,checks:93,odd_even_positions:93*7680,indices_validated:[1,714240],old_list_length:fullDivisors.length,
    short_list_length:shortDivisors.length,old_filter_visits:93*fullDivisors.length,
    short_filter_visits:93*shortDivisors.length,old_progressions:packets.reduce((s,p)=>s+p.baseline_divisors,0),
    short_progressions:packets.reduce((s,p)=>s+p.short_divisors,0),total_primes:packets.reduce((s,p)=>s+p.prime_count,0)};
}

const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
const here = __dirname, load = n => fs.readFileSync(path.join(here,n),"utf8");
const sha = s => crypto.createHash("sha256").update(s,"utf8").digest("hex");
const original = load("../SmallWheel.lean"), spec = JSON.parse(load("packets.json"));
const optimized = specialize(original, load("divisor-proof.lean.inc"));
if (sha(original) !== spec.original_sha256 || sha(optimized) !== spec.optimized_sha256 ||
    optimized !== load("SmallWheel.lean")) throw Error("Lean source digest mismatch");
const numbers = s => s.match(/\d+/g).map(Number);
const old = numbers(original.split("private def smallDivisors : List Nat := [",2)[1].split("]",1)[0]);
const short = numbers(optimized.split("private def shortDivisors : List Nat :=",2)[1].split("]",1)[0]);
const replay = comparePrimes(original, old, short, sha);
for(const key of Object.keys(replay)) {
  if(JSON.stringify(replay[key])!==JSON.stringify(spec[key])) throw Error("Replay mismatch: " + key);
}
console.log(JSON.stringify({packets:replay.checks,positions:replay.odd_even_positions,
                           original:replay.old_progressions,selected:replay.short_progressions}));
