import { readFileSync } from "node:fs";
const read = f => readFileSync(new URL(f, import.meta.url), "utf8");
const target = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H";
const original = [1, 2].map(i => read("../prime-operands/proofs/" + target + i + ".lean"));
const table = read("OperandRanks.lean"), receipt = JSON.parse(read("verification.json"));
const primeMask = BigInt(table.match(/def primeBits : ℕ := (0x[0-9a-f]+)/)[1]);
const packed = BigInt(table.match(/def packedRanks : ℕ := (0x[0-9a-f]+)/)[1]);
const prime = new Uint8Array(31111).fill(1);
prime[0] = prime[1] = 0;
for (let p = 2; p*p < prime.length; p++)
  if (prime[p]) for (let k = p*p; k < prime.length; k += p) prime[k] = 0;
function rank(n) {
  const k = Math.floor(n/8), start = 8*k;
  let count = Number((packed >> BigInt(12*k)) & 4095n);
  for (let i = start; i < n; i++) count += Number((primeMask >> BigInt(i)) & 1n);
  return count;
}
let total = 0;
for (let i = 0; i <= 31111; i++) {
  if (rank(i) !== total) throw new Error("Wrong strict rank at " + i);
  if (i < 31111) {
    if (Number((primeMask >> BigInt(i)) & 1n) !== prime[i]) throw new Error("Wrong physical bit at " + i);
    total += prime[i];
  }
}
if (total !== 3350) throw new Error("Wrong terminal prime count");
const nibble = [0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
for (const [windowIndex, sat] of original.entries()) {
  const ps = JSON.parse(sat.match(/def MLm : List ℕ := (\[[^\]]+\])/)[1]);
  if (BigInt(sat.match(/private def primeBits : ℕ :=\s*(0x[0-9a-f]+)/)[1]) !== primeMask)
    throw new Error("Original operand mask mismatch");
  const checkpoints = [...sat.matchAll(/theorem delta\d+ : [^\n]+?\.runL (\d+) (\d+) (\d+) =/g)];
  const row = {window:windowIndex+1, checkpoints:checkpoints.length, original_negative_interval_weights:0, originally_nonempty:0, total_original_operand_width:0, new_short_bit_tests:0, total_negative_ranks:0, weighted_check_mod1000000007:0};
  for (const cp of checkpoints) {
    const [width, n, start] = cp.slice(1).map(Number);
    for (let j = 0; j < n; j++) {
      const at = start + j*width;
      for (const p of ps) {
        const quotient = Math.floor(30110134441897/p);
        if (Math.floor(quotient/(2*at+1)) <= p) break;
        if (p < 173) continue;
        const a = Math.floor(31110/p)+1;
        const b = Math.max(a, Math.min(31111,Math.floor(quotient/(2*(at+width)+1))+1));
        const l = Math.min(b,Math.max(a,p+1));
        const value = rank(b) - rank(l), cut = BigInt(p+1);
        const crop = (primeMask >> cut) << cut;
        const mask = (crop >> BigInt(a)) & ((1n << BigInt(b-a))-1n);
        let physical = 0;
        for (const digit of mask.toString(16)) physical += nibble[parseInt(digit,16)];
        if (physical !== value) throw new Error(JSON.stringify({p,a,b,physical,value}));
        row.original_negative_interval_weights++;
        row.originally_nonempty += Number(value !== 0);
        row.total_original_operand_width += b-a;
        row.new_short_bit_tests += b%8 + l%8;
        row.total_negative_ranks += value;
        row.weighted_check_mod1000000007 = (row.weighted_check_mod1000000007 + value*(p+1))%1000000007;
      }
    }
  }
  for (const [key,value] of Object.entries(row))
    if (receipt.verified_windows[windowIndex][key] !== value) throw new Error("Wrong committed "+key);
  console.log(row);
}
