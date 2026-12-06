"use strict";

function makeTinyRough(source) {
  const limit = 4096, flag = new Uint8Array(limit+1).fill(1);
  flag[0]=flag[1]=0;
  // Trial division supplies an independent table for the few thousand odd arguments.
  for(let n=2;n<=limit;n++)for(let d=2;d*d<=n;d++)if(n%d===0){flag[n]=0;break;}
  const ranks = new Uint16Array(limit+1);
  for(let n=1;n<=limit;n++)ranks[n]=ranks[n-1]+flag[n];
  let base=0n, offsets=0n;
  for(let i=0;i<limit/2;i++){
    const block=Math.floor(i/32), first=2*(32*block)+1, n=2*i+1;
    const start=ranks[first], delta=ranks[n]-start;
    if(i%32===0)base|=BigInt(start)<<BigInt(10*block);
    if(delta<0||delta>=32)throw Error("offset overflow");
    offsets|=BigInt(delta)<<BigInt(5*i);
  }
  for(let n=0;n<=limit;n++){
    const i=Math.max(0,Math.floor((n-1)/2));
    const result=n===2?1:Number((base>>BigInt(10*Math.floor(i/32)))%1024n+(offsets>>BigInt(5*i))%32n);
    if(result!==ranks[n])throw Error("rank mismatch at "+n);
  }
  const helpers=`namespace W854.TinyRough
private def base : ℕ := 0x${base.toString(16)}
private def offsets : ℕ := 0x${offsets.toString(16)}
def tiny (n : ℕ) : ℕ :=
  if n=2 then 1 else
    let i := (n-1)/2
    (base >>> (10*(i/32)))%1024 + (offsets >>> (5*i))%32
def tiered (n : ℕ) : ℕ :=
  if n<4097 then tiny n else WheelTableA10425.fast n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem values : ∀ i : Fin 4097, tiny i = WheelTableA10425.fast i := by decide +kernel

theorem same : tiered = WheelTableA10425.fast := by
  funext n
  by_cases h : n<4097
  · simpa [tiered,h] using values ⟨n,h⟩
  · simp [tiered,h]

theorem fromTiny {x y c : ℕ} (h : CompactRank10425Wheel.roughFor tiered x y = c) :
    CompactRank10425Wheel.roughFor WheelTableA10425.fast x y = c := by
  rwa [same] at h
end W854.TinyRough
`;
  const start=source.indexOf("namespace W854.MeisselRough"),end=source.indexOf("end W854.MeisselRough",start);
  if(start<0||end<start)throw Error("Missing rough-count declarations");
  let n=0;
  const body=source.slice(start,end).replace("namespace W854.MeisselRough","namespace W854.MeisselRough\nopen W854.TinyRough (fromTiny)").replace(/^(theorem rough_\d+ : roughFor WheelTableA10425.fast \d+ \d+ = \d+ :=) by decide \+kernel$/gm,
    (_,head)=>{n++;return head+" fromTiny (by decide +kernel)";});
  if(n!==64)throw Error("Missing expected rough counts: "+n);
  const result=source.slice(0,start)+helpers+"\n"+body+source.slice(end);
  return {result, module:"import W854MeisselBridge\n\n"+helpers+"\n#print axioms W854.TinyRough.fromTiny\n",
    checked:ranks.length,last:ranks[limit],base_hex_digits:base.toString(16).length,offset_hex_digits:offsets.toString(16).length,changed:n};
}

if(typeof module!=="undefined"){
  module.exports={makeTinyRough};
  if(require.main===module){
    const fs=require("node:fs"),path=require("node:path"),id="OeisA247824.conjecture_2.R2.H2.R1.H1.lean";
    const src=fs.readFileSync(path.join(__dirname,"..","compact",id),"utf8"),out=makeTinyRough(src);
    fs.writeFileSync(path.join(__dirname,"TinyRough.lean"),out.module);
    fs.writeFileSync(path.join(__dirname,id),out.result);
  }
}
