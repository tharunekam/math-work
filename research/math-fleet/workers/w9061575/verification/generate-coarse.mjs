import {readFileSync} from "node:fs";

// The coarse and byte certificates are independently checked against the same bit sieve.
const old=readFileSync(new URL("../byte-sieve/ByteData.lean",import.meta.url),"utf8");
const literal=/^def bits : ℕ := (0x[0-9a-f]+)$/m.exec(old)[1];
const bits=BigInt(literal);
const bases=[0];
for(let q=0;q<3125;q++) {
  let word=(bits>>BigInt(64*q))&((1n<<64n)-1n), count=0;
  while(word!==0n){word&=word-1n;count++;}
  bases.push(bases[q]+count);
}
function values(page) {
  let result=0n;
  for(let j=63;j>=0;j--)result=(result<<15n)+BigInt(bases[64*page+j]??0);
  return "0x"+result.toString(16);
}
function pages(lo,hi,depth) {
  const pad="  ".repeat(depth);
  if(lo===hi)return pad+values(lo);
  const m=(lo+hi+1)>>1;
  return pad+"if page < "+m+" then\n"+pages(lo,m-1,depth+1)+"\n"+pad+"else\n"+pages(m,hi,depth+1);
}
function certify(check,total,chunk,tag){ const declarations=[]; const name=(k,l)=>tag+'_'+k+'_'+l; const pack=(k,n)=>{const nm=name(k,n); if(n<=chunk){declarations.push('private theorem '+nm+' : allOK '+check+' '+n+' '+k+' = true := by decide +kernel');return nm}const l=chunk*Math.max(1,Math.floor(Math.ceil(n/chunk)/2));const lnm=pack(k,l),rnm=pack(k+l,n-l);declarations.push('private theorem '+nm+' : allOK '+check+' '+n+' '+k+' = true :=\n  joinOK '+l+' '+(n-l)+' '+k+' '+lnm+' '+rnm);return nm};const final=pack(0,total);return {text:declarations.join('\n\n'),final}}

const template="import CoarsePrefix\nimport PrimeBitmap\nimport Check\n\nnamespace A257926Finite.CoarseData\nopen Legendre\n\ndef bits : ℕ := __BITS__\n\nprivate def coarsePage (page : ℕ) : ℕ :=\n__PAGES__\n\ndef coarse (n : ℕ) : ℕ := (coarsePage (n/64) >>> (15*(n%64)))%32768\n\nprivate def coarseOK (q : ℕ) : Bool := decide (coarse (q+1) = coarse q + CoarsePrefix.sumBytes bits q 8)\n\nset_option maxRecDepth 4096\n\n__EDGES__\n\nprivate theorem steps (q : ℕ) (hq : q < 3125) :\n    coarse (q+1) = coarse q + CoarsePrefix.sumBytes bits q 8 :=\n  of_decide_eq_true (getOK 3125 0 q (Nat.zero_le _) (by omega) batch_0_3125)\n\nprivate theorem edges (q : ℕ) (hq : q < 25000) :\n    CoarsePrefix.base coarse bits (q+1) = CoarsePrefix.base coarse bits q +\n      BytePrefix.pop (BytePrefix.byteAt bits q) :=\n  CoarsePrefix.edge coarse bits q (steps (q/8) (by omega))\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem verified_bits : bits = BitSieve.primeBits := by decide +kernel\n\nend A257926Finite.CoarseData\n\nnamespace A257926Finite.CoarseView\n\nabbrev primePrefix := BytePrefix.rank (CoarsePrefix.base CoarseData.coarse CoarseData.bits) CoarseData.bits\n\ntheorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n :=\n  BytePrefix.count_eq (base := CoarsePrefix.base CoarseData.coarse CoarseData.bits)\n    (bits := CoarseData.bits) (by decide) CoarseData.edges\n    (fun i hi => by simpa only [CoarseData.verified_bits] using BitSieve.primeBits_correct i hi) h\n\nend A257926Finite.CoarseView\n";
process.stdout.write(template.replace("__BITS__",literal).replace("__PAGES__",pages(0,48,1))
  .replace("__EDGES__",certify("coarseOK",3125,64,"batch").text));
