"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function verifyThreeDistinct(source, sha256) {
  const required = 1000000, start = 90286;
  const groups = [...source.matchAll(/def ys(\d+) : List ℕ := \[([^\]]*)\]/g)];
  if (groups.length !== 32 || groups.some((g,i)=>Number(g[1])!==i)) throw Error("Wrong original y groups");
  const original = groups.flatMap(g=>g[2].split(",").map(v=>Number(v.trim())));
  if (original.length !== 510 || new Set(original).size !== 510) throw Error("Wrong source witnesses");
  const extra = [848,712,1096,1258,1138,729,777,969,932,876,1128,632,709,1006,567,972,646,657,734,1222,748,946,1368,1410,819,863,904,1024,672,674,758,847,880,886,536,578,596,602];
  const all = original.concat(extra);
  if (new Set(all).size !== all.length) throw Error("Repeated witness");
  const greatest = Math.max(...all);
  const totient = Uint32Array.from({length:greatest+1},(_,i)=>i);
  for(let p=2;p<=greatest;p++) if(totient[p]===p) {
    for(let y=p;y<=greatest;y+=p) totient[y]-=totient[y]/p;
  }
  for(const y of all){
    let coprime=0;
    for(let i=1;i<=y;i++){
      let a=i,b=y;
      while(b){const r=a%b;a=b;b=r;}
      if(a===1)coprime++;
    }
    if(coprime!==totient[y]) throw Error("Totient mismatch at "+y);
  }
  function baseSet(ys) {
    const bytes = new Uint8Array(Math.ceil((required+1)/8));
    for(const y of ys) for(let x=0;x**4<=required;x++){
      const value=x**4+y*totient[y];
      if(value>required)break;
      bytes[value>>3]|=1<<(value%8);
    }
    let hex = "";
    for(let i=bytes.length-1;i>=0;i--)hex+=bytes[i].toString(16).padStart(2,"0");
    return {value:BigInt("0x"+hex),hash:sha256(bytes)};
  }
  const lowBits=(1n<<BigInt(required+1))-1n;
  const tail=lowBits ^ ((1n<<BigInt(start))-1n);
  function masks(ys) {
    const base=baseSet(ys);
    let one=0n,two=0n,three=0n;
    for(let z=1;z*(z+1)/2<=required;z++){
      const hit=(base.value<<BigInt(z*(z+1)/2))&lowBits;
      three|=two&hit;two|=one&hit;one|=hit;
    }
    return {missing:tail & ~three, hash:base.hash};
  }
  const prior=masks(original), strengthened=masks(all);
  let failed=0;
  for(let mask=prior.missing;mask!==0n;mask&=mask-1n)failed++;
  if(failed!==241 || strengthened.missing!==0n) throw Error("Distinct-triangle certificate failed");
  return {checked_range:[start,required],size:required-start+1,distinct_positive_z:3,
    original_y:original.length,original_tail_failures:failed,extra_y:extra,
    all_y:all.length,greatest_y:greatest,remaining_tail_failures:0,
    old_base_sha256_little_endian_bitset:prior.hash,
    extended_base_sha256_little_endian_bitset:strengthened.hash};
}

if (require.main === module) {
  const file = process.argv[2] || path.join(__dirname,"../proofs/oeis-a262982.R2.H1.lean");
  const bytes = fs.readFileSync(file);
  const sourceGit = crypto.createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
  if (sourceGit !== "d0b864c5c151f98f47c9157d6e9629d2f0e6b6c8") throw Error("Unrecognized certificate source");
  const result = verifyThreeDistinct(bytes.toString("utf8"),data =>
    crypto.createHash("sha256").update(data).digest("hex"));
  process.stdout.write(JSON.stringify(result,null,2) + "\n");
}
module.exports = verifyThreeDistinct;
