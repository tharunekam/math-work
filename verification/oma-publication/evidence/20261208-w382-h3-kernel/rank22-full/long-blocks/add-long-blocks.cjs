function addLongBlocks(source) {
  const boundary = "def packs (cap : Nat → Nat) (board : Nat) : Bool :=";
  const baseStart = "  (decide (cost cap board 45 [22,23] ≤ 18) ||";
  const checkedStart = "  simp only [packs, Bool.or_eq_true] at ok\n  rcases ok with contiguous | parity";
  const finalLine = "   decide (cost cap board 45 [23,22] ≤ 18)) ||\n  decide (cap (residue board 1 22 23) + cap (residue board 0 23 22) ≤ 18)";
  for (const marker of [boundary, baseStart, checkedStart, finalLine]) {
    if (source.split(marker).length !== 2) throw Error("H2 source changed at "+marker);
  }
  const capacities = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17];
  const newBounds = [];
  for (let n=24; n<=29; n++) {
    const previous=n===24?"FourTermInterval.ForwardCap44.all":"long"+(n-1);
    const method=capacities[n]>capacities[n-1]?"next":"upper";
    const byProof=method==="next"?"by decide":"by decide +kernel";
    newBounds.push("set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\nprivate theorem long"+n+" : FourTermInterval.Capped.CapsValid ["+capacities.slice(0,n+1).join(",")+"] :=\n  FourTermInterval.Capped.extend "+previous+" (FourTermInterval.Capped."+method+" "+previous+" ("+byProof+"))");
  }
  const scored = `private def longFits (cap : Nat → Nat) (board : Nat) : Bool :=
  (decide (cap (block board 45 19) + 15 ≤ 18) ||
   decide (cap (block board 45 21) + 14 ≤ 18)) ||
   decide (cap (block board 45 16) + 17 ≤ 18)

private theorem longFits_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool}
    {board : Nat} (free : Free s 90) (support : Supports s board)
    (ok : longFits cap board = true) : count s 45 45 ≤ 18 := by
  have cut (k n b : Nat) (width : k+n = 45) (small : k ≤ 23)
      (tail : FourTermInterval.Capped.bound [${capacities.join(",")}] n ≤ b)
      (low : cap (block board 45 k) + b ≤ 18) : count s 45 45 ≤ 18 := by
    have front := block_upper (start := 45) (length := k) (word := board) oracle free
      (by omega) small (fun i _ hi on => support i (by omega) on)
    have back := FourTermInterval.Capped.bound_sound long29 free (45+k) n (by omega)
    calc
      count s 45 45 = count s 45 k + count s (45+k) n := by
        simpa only [width] using count_append s 45 k n
      _ ≤ cap (block board 45 k) + b := Nat.add_le_add front (Nat.le_trans back tail)
      _ ≤ 18 := low
  simp only [longFits, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (a | b) | c
  · exact cut 19 26 15 (by decide) (by decide) (by decide) a
  · exact cut 21 24 14 (by decide) (by decide) (by decide) b
  · exact cut 16 29 17 (by decide) (by decide) (by decide) c`;
  return source.replace(boundary,newBounds.join("\n\n")+"\n\n"+scored+"\n\n"+boundary)
    .replace(baseStart,"  longFits cap board ||\n  ((decide (cost cap board 45 [22,23] ≤ 18) ||")
    .replace(finalLine,finalLine+")")
    .replace(checkedStart,"  simp only [packs, Bool.or_eq_true] at ok\n  rcases ok with long | rest\n  · exact longFits_sound oracle free support long\n  rcases rest with contiguous | parity");
}

if (require.main === module) {
  const fs = require("node:fs");
  const [input,output] = process.argv.slice(2);
  if (!input || !output) throw Error("Usage: node add-long-blocks.cjs original-H2.lean output-H2.lean");
  fs.writeFileSync(output, addLongBlocks(fs.readFileSync(input, "utf8")));
}
module.exports={addLongBlocks};
