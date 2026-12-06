"use strict";
function balancedVersion(source, core) {
  const start=source.indexOf("private def spread : ℕ → ℕ → ℕ");
  const end=source.indexOf("private def word (q : ℕ)",start);
  if (start<0 || end<start) throw Error("Missing linear spread implementation");
  const merged=(source.slice(0,start)+core+"\n"+source.slice(end))
    .replaceAll("spread 256 (packet i)","spreadTree 8 (packet i)")
    .replace("spread_spec 256 (packet i) q r (by dsimp [q]; omega)",
             "spreadTree_spec 8 (packet i) q r (by change q < 256; dsimp [q]; omega)");
  if (merged.includes("spread 256")||merged.includes("spread_spec")||
      merged.split("spreadTree 8 (packet i)").length!==3) throw Error("Unmatched proof bridge");
  return merged;
}

function compareSpread(text, sha) {
  const words=[...text.split("private def packet (i : ℕ) : ℕ :=",2)[1].split("\n",1)[0]
    .matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
  const table=BigInt(text.match(/private def spreadByte \(x : ℕ\) : ℕ :=\n  \((0x[0-9a-f]+)/)[1]);
  const mask30=(1n<<30n)-1n;
  const byte=x=>(table>>(30n*(x%256n)))&mask30;
  const bits=x=>x===0n?0:x.toString(2).length;
  function join(upper,lower,shift,m) {
    const left=upper<<BigInt(shift);
    m.shifted_output_bits+=bits(left);
    m.union_input_bits+=bits(left)+bits(lower);
    m.nodes++;
    return left|lower;
  }
  function linear(n,x,m) {
    return n ? join(linear(n-1,x>>8n,m),byte(x),30,m) : 0n;
  }
  function balanced(d,x,m) {
    if(!d) return byte(x);
    const half=1<<(d-1);
    const high=balanced(d-1,x>>BigInt(8*half),m);
    const low=balanced(d-1,x,m)&((1n<<BigInt(30*half))-1n);
    return join(high,low,30*half,m);
  }
  const init=()=>({shifted_output_bits:0,union_input_bits:0,nodes:0});
  const old=init(), next=init(), packets=[];
  for(const [i,word] of words.entries()) {
    const a=linear(256,word,old), b=balanced(8,word,next);
    if(a!==b) throw Error("Expanded flag mismatch in packet " + i);
    packets.push({i, expanded_mask_hex_sha256:sha(a.toString(16))});
  }
  return {linear:old,balanced:next,packets};
}

const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const sha=t=>crypto.createHash("sha256").update(t,"utf8").digest("hex");
const source=read("../SmallWheel.lean"),spec=JSON.parse(read("packets.json"));
const candidate=balancedVersion(source,read("spread-tree.lean.inc"));
if(sha(source)!==spec.input_sha256||sha(candidate)!==spec.output_sha256||candidate!==read("SmallWheel.lean")) {
  throw Error("Lean source digest mismatch");
}
const data=compareSpread(source,sha);
for(const key of Object.keys(data)) if(JSON.stringify(data[key])!==JSON.stringify(spec[key])) {
  throw Error("Numerical replay mismatch: "+key);
}
console.log(JSON.stringify({packets:data.packets.length,linear:data.linear,balanced:data.balanced}));
