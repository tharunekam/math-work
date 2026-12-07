import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";

function packetPrelude(source) {
  const hit=source.match(/^def certifiedPrimeBits : ℕ := (0x[0-9a-f]+)$/m);
  if(!hit || !source.includes("def bits : ℕ := BitSieve.certifiedPrimeBits"))throw Error("Apply share-prime-bitmap.mjs first");
  const raw=BigInt(hit[1]), boundary=200000, full=(1n<<4096n)-1n;
  const sieve=new Uint8Array(boundary+1);sieve.fill(1,2);
  for(let p=2;p*p<=boundary;p++)if(sieve[p])for(let m=p*p;m<=boundary;m+=p)sieve[m]=0;
  const prefix=new Uint32Array(boundary+2);
  for(let i=0;i<=boundary;i++)prefix[i+1]=prefix[i]+sieve[i];
  const count=i=>prefix[Math.min(i,boundary+1)];
  const pages=[];
  for(let j=0;j<49;j++) {
    let ranks=0n;
    for(let k=0;k<64;k++) {
      const start=4096*j+64*k,base=count(start);let row=BigInt(base);
      for(let t=0;t<8;t++) {
        const delta=count(start+8*t)-base;
        if(delta>=32||base>=65536)throw Error("Rank fields overflow");
        row|=BigInt(delta)<<BigInt(16+5*t);
      }
      ranks|=row<<BigInt(56*k);
    }
    pages.push((((raw>>BigInt(4096*j))&full)<<3584n)|ranks);
  }
  let reconstructed=0n;
  for(let j=0;j<pages.length;j++)reconstructed|=(pages[j]>>3584n)<<BigInt(4096*j);
  if(reconstructed!==raw)throw Error("Prime bitmap reconstruction mismatch");
  for(let n=0;n<=boundary;n++) {
    const q=Math.floor(n/8),page=pages[Math.floor(q/512)],row=page>>BigInt(56*(Math.floor(q/8)%64));
    const base=Number(row&65535n)+Number((row>>BigInt(16+5*(q%8)))&31n);
    const byte=Number((page>>BigInt(3584+8*(q%512)))&255n);
    let rank=base;for(let t=0;t<n%8;t++)rank+=(byte>>t)&1;
    if(rank!==prefix[n]||((byte>>(n%8))&1)!==sieve[n])throw Error("Prime or rank mismatch at "+n);
  }
  function tree(lo,hi,indent) {
    if(hi-lo===1)return indent+"0x"+pages[lo].toString(16);
    const mid=Math.floor((lo+hi)/2);
    return indent+"if i < "+mid+" then\n"+tree(lo,mid,indent+"  ")+"\n"+indent+"else\n"+tree(mid,hi,indent+"  ");
  }
  function contents(lo,hi) {
    if(hi-lo===1)return "(Packets.primePage "+lo+")";
    const mid=Math.floor((lo+hi)/2);
    return "("+contents(lo,mid)+" ||| ("+contents(mid,hi)+" <<< "+(4096*(mid-lo))+"))";
  }
  const newData=`namespace Packets\n\ndef page (i : ℕ) : ℕ :=\n${tree(0,49,"  ")}\n\ndef primePage (i : ℕ) : ℕ := page i >>> 3584\n\ndef prefixAt (p q : ℕ) : ℕ :=\n  let r := p >>> (56*((q/8)%64))\n  r%65536 + (r >>> (16+5*(q%8)))%32\n\nend Packets\n\ndef certifiedPrimeBits : ℕ :=\n  ${contents(0,49)}`;
  function joins() {
    function make(a,b,indent) {
      const width=b-a;
      if(width<=128)return indent+"(by decide +kernel)";
      const mid=Math.floor((a+b)/2);
      return indent+"(joinOK (f := edgeOK) "+(mid-a)+" "+(b-mid)+" "+a+"\n"+
        make(a,mid,indent+"  ")+"\n"+make(mid,b,indent+"  ")+")";
    }
    return "  exact\n"+make(0,25000,"    ");
  }
  const numericSection=`namespace A257926Finite.CoarseData\nopen Legendre\nopen BitSieve\n\nprivate def localByte (q : ℕ) := BytePrefix.byteAt (Packets.primePage (q/512)) (q%512)\nprivate def base (q : ℕ) := Packets.prefixAt (Packets.page (q/512)) q\nprivate def edgeOK (q : ℕ) := decide (base (q+1) = base q + BytePrefix.pop (localByte q))\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem allEdges : allOK edgeOK 25000 0 = true := by\n${joins()}\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem pages : ∀ i : Fin 49,\n    Packets.primePage i.val = (certifiedPrimeBits >>> (4096*i.val))%(2^4096) := by decide +kernel\n\nprivate theorem local_correct (q : ℕ) (hq : q ≤ 25000) :\n    localByte q = BytePrefix.byteAt certifiedPrimeBits q := by\n  unfold localByte\n  rw [pages ⟨q/512, by omega⟩]\n  apply Nat.eq_of_testBit_eq\n  intro t\n  change (((((certifiedPrimeBits >>> (4096*(q/512))) % 2^4096) >>> (8*(q%512))) % 2^8).testBit t) =\n    (((certifiedPrimeBits >>> (8*q)) % 2^8).testBit t)\n  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]\n  by_cases ht : t < 8\n  · have hz : 8 * (q%512) + t < 4096 := by omega\n    simp only [decide_eq_true ht,decide_eq_true hz,Bool.true_and]\n    congr 1 <;> omega\n  · simp [ht]\n\nprivate theorem steps (q : ℕ) (hq : q < 25000) :\n    base (q+1) = base q + BytePrefix.pop (BytePrefix.byteAt certifiedPrimeBits q) := by\n  rw [← local_correct q (by omega)]\n  exact of_decide_eq_true (getOK 25000 0 q (Nat.zero_le _) (by omega) allEdges)\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem verified_bits : certifiedPrimeBits = primeBits := by decide +kernel\n\ndef rank (n : ℕ) : ℕ :=\n  let q := n/8\n  let p := Packets.page (q/512)\n  Packets.prefixAt p q + BytePrefix.pop (BytePrefix.byteAt (p >>> 3584) (q%512) % 2^(n%8))\n\nend A257926Finite.CoarseData\n\nnamespace A257926Finite.CoarseView\n\nabbrev primePrefix := CoarseData.rank\n\ntheorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n := by\n  have hc := BytePrefix.count_eq (base := CoarseData.base) (bits := BitSieve.certifiedPrimeBits)\n    (by decide) CoarseData.steps (fun i hi => by\n      simpa only [CoarseData.verified_bits] using BitSieve.primeBits_correct i hi) h\n  change Nat.count Nat.Prime n = CoarseData.base (n/8) + BytePrefix.pop (CoarseData.localByte (n/8) % 2^(n%8))\n  rw [CoarseData.local_correct (n/8) (by omega)]\n  exact hc\n\nend A257926Finite.CoarseView`;
  const mod=/section FromCoarseData\n[\s\S]+?\nend FromCoarseData/g;
  if([...source.matchAll(mod)].length!==1)throw Error("Expected one assembled CoarseData section");
  // The former scoped options belong to a declaration; do not leave them on a namespace command.
  const def=/((?:^set_option [\w.]+ \d+ in\n)*)^def certifiedPrimeBits : ℕ := 0x[0-9a-f]+$/gm;
  return {output:source.replace(def,newData).replace(mod,"section FromCoarseData\n"+numericSection+"\nend FromCoarseData"),rankTests:boundary+1, pages:pages.length, edgeTests:25000, packedBitsPerBlock:120, primeCount:prefix[boundary+1]};
}

const [input, output, moduleDir] = process.argv.slice(2);
if (!input || !output || resolve(input) === resolve(output)) {
  throw Error("Usage: node packet-prefix.mjs INPUT.lean DISTINCT_OUTPUT.lean [MODULE_DIR]");
}
const {output:source,...summary} = packetPrelude(readFileSync(input,"utf8"));
writeFileSync(output,source);
if (moduleDir) {
  mkdirSync(moduleDir,{recursive:true});
  const headers={ConcreteSieve:"import BitSieve\n",CoarseData:"import CoarsePrefix\nimport PrimeBitmap\nimport Check\n"};
  for (const [name,header] of Object.entries(headers)) {
    const start="section From"+name+"\n", end="\nend From"+name;
    const a=source.indexOf(start), b=source.indexOf(end,a);
    if (a<0 || b<0) throw Error("Missing generated section "+name);
    writeFileSync(join(moduleDir,name+".lean"),header+source.slice(a+start.length,b)+"\n");
  }
}
console.log(JSON.stringify(summary));
