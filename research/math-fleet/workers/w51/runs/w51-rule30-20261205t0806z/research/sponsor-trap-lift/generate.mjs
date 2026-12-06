function generateTrap(trapPack) {
  const W = 24;
  const D = 256;
  const K = 829;
  const L = [5,5,3,5,3,5,3,5,5,5,5,3,5,5,5,3,5,3];
  const word = L.map(gap => "1" + "0".repeat(gap - 1)).join("") + "1";
  const packed = BigInt(trapPack);
  const codes = Array.from({length: K}, (_, rank) =>
    Number((packed >> BigInt(16 * rank)) & 65535n));
  const rankOf = new Map(codes.map((value, rank) => [value, rank]));
  if (rankOf.size !== K) throw new Error("Duplicate source code in sponsor trap");

  // At an odd tick the center is white. At its successor it is black.
  function doubleStep(row, exterior, width) {
    const widthMask = 2 ** width - 1;
    const extended = row + exterior * 2 ** width;
    const even = ((extended << 1) ^ (extended | (extended >>> 1))) & (2 * widthMask + 1);
    return (((even << 1) + 1) ^ (even | (even >>> 1))) & widthMask;
  }

  const next = codes.map(code => Array.from({length: 4}, (_, lowBits) => {
    const target = rankOf.get(doubleStep(code, lowBits, 16));
    if (target === undefined) throw new Error("Original trap is not closed");
    return target;
  }));

  const rows = [Array(K).fill((1n << 256n) - 1n)];
  const counts = [K * D];
  const sources = [];
  const calls = [];
  const marks = new Uint16Array(K * D);
  let frontier = Array.from({length: K * D}, (_, v) => v);
  for (let phase = 0; phase < word.length; phase++) {
    const following = [];
    const masks = Array(K).fill(0n);
    let matching = 0;
    for (const state of frontier) {
      const rank = Math.floor(state / D);
      const high = state % D;
      if ((codes[rank] & 1) !== Number(word[phase])) continue;
      matching++;
      const window = codes[rank] + high * 65536;
      const nextRank = next[rank][high % 4];
      for (let exterior = 0; exterior < 4; exterior++) {
        const actual = doubleStep(window, exterior, W);
        if (codes[nextRank] !== actual % 65536) throw new Error("Wrong successor rank");
        const highNext = actual >>> 16;
        const target = nextRank * D + highNext;
        if (marks[target] === phase + 1) continue;
        marks[target] = phase + 1;
        following.push(target);
        masks[nextRank] |= 1n << BigInt(highNext);
      }
    }
    sources.push(matching);
    calls.push(4 * matching);
    counts.push(following.length);
    rows.push(masks);
    frontier = following;
  }
  if (frontier.length) throw new Error("The full word has a path through the lifted strip");
  const files=[],arr=a=>" #["+a.join(",")+"]",hex=n=>"0x"+BigInt(n).toString(16);
  let s=["import W51SponsorTrapLift","","namespace W51.Trap553535355553555353","open W51.SponsorTrapLift",
  "open Ruliology.CellularAutomata","","set_option maxRecDepth 65536","set_option maxHeartbeats 0",""];
  s.push("def word := Rule30GateTrapWords.gapWord ["+L.join(",")+"]","def codes : Array Nat :="+arr(codes),
  "def indices : Array Nat :="+arr(next.map(row=>hex(row.reduce((a,v,i)=>a+(BigInt(v)<<BigInt(10*i)),0n)))),
  "","def masks : Nat → Nat → Nat","  | 0,_ => 2^256-1");
  for(let i=1;i<rows.length;i++){
    let m=rows[i];
    if(m.every(v=>!v))continue;
    s.push("  | "+i+",j => ("+arr(m.map(n=>n?hex(n):"0"))+" : Array Nat).getD j 0")
  }
  s.push("  | _,_ => 0","","def check (i : Nat) := gate codes indices (masks i) (masks (i+1)) (word.getD i false)",
  "","theorem starts : Initial codes := by","  have list : (List.range 829).map (fun j => codes.getD j 0)=Rule30GateTrap.trap.map Rule30StripCertificates.encList := by decide +kernel",
  "  intro q member","  have present : Rule30StripCertificates.encList q∈Rule30GateTrap.trap.map Rule30StripCertificates.encList := List.mem_map.mpr ⟨q,member,rfl⟩",
  "  rw [←list] at present","  obtain ⟨j,jb,h⟩ := List.mem_map.mp present","  exact ⟨j,List.mem_range.mp jb,h⟩",
  "","theorem initial_mask (j h : Nat) (_jb : j<829) (hb : h<256) : (masks 0 j).testBit h=true := by",
  "  change ((2:Nat)^256-1).testBit h=true","  simp [Nat.testBit_two_pow_sub_one,hb]","","#print axioms starts",
  "#print axioms initial_mask","end W51.Trap553535355553555353","");
  files.push({name:"W51TrapLiftData",source:s.join("\n")});
  let stageNames=[];
  for(let i=0;i<word.length;i++){
    let name="W51TrapLiftStage"+String(i).padStart(2,"0");
    stageNames.push(name);
    s=["import W51TrapLiftData","","namespace W51.Trap553535355553555353","open W51.SponsorCausalStrip","",
    "set_option maxRecDepth 65536","set_option maxHeartbeats 0","set_option Elab.async false",""];
    let n=0;
    function span(a,k){
      let name="r"+i+"_"+n++,sig="Span (check "+i+") "+a+" "+k;
      if(k<=16){
        s.push("private theorem "+name+" : "+sig+" := by unfold Span; decide +kernel");
        return name
      }
      let p=Math.floor(k/2),q=k-p,x=span(a,p),y=span(a+p,q);
      s.push("private theorem "+name+" : "+sig+" := join (a := "+p+") (b := "+q+") "+x+" "+y);
      return name
    }
    let root=span(0,K);
    s.push("","theorem verified"+i+" : Span (check "+i+") 0 829 := "+root,"","#print axioms verified"+i,
    "end W51.Trap553535355553555353","");
    files.push({name,source:s.join("\n")})
  }
  s=stageNames.map(n=>"import "+n);
  s.push("","namespace W51.Trap553535355553555353","open W51.SponsorTrapLift","open Ruliology.CellularAutomata",
  "open Rule30GateTrapWords (Reads)","open Rule30PeriodTwoSideways (u empty)","","theorem trap_accepts : Rule30GateTrap.TrapPath word := (Rule30GateTrap.trapPath_iff_trapDfaAccepts word).mpr (by decide +kernel)",
  "","theorem excludes_after_entry (R : Nat → Bool) (s : Nat) (trapped : Rule30GateTrap.win R (2*s+1)∈Rule30GateTrap.trap) : ¬Reads (u R) s word := by",
  "  apply excludes codes indices word masks starts initial_mask (by intro j; rfl) _ R s trapped",
  "  intro i","  obtain ⟨i,small⟩ := i","  change i<"+word.length+" at small","  have cases : "+[...word].map((_,i)=>"i="+i).join(" ∨ ")+" := by omega",
  "  rcases cases with "+[...word].map(()=>"eq").join("|"),...[...word].map((_,i)=>"  · subst i; exact verified"+i),
  "","theorem empty_after_146 (s : Nat) (late : 146≤s) : ¬Reads (u empty) s word := by","  apply excludes_after_entry",
  "  have stuck := Rule30GateTrap.win_mem_trap empty (t0:=293) (by decide) Rule30GateTrap.entry_empty (s-146)",
  "  rwa [show 293+2*(s-146)=2*s+1 by omega] at stuck","","#print axioms trap_accepts","#print axioms excludes_after_entry",
  "#print axioms empty_after_146","end W51.Trap553535355553555353","");
  files.push({name:"W51TrapLiftResult",source:s.join("\n")});
  return{files,stats:{gap:L.join(""),white_samples:word.length,width:W,source_states:counts,matched_states:sources,total_matched:sources.reduce((a,b)=>a+b,0),actual_arcs:calls.reduce((a,b)=>a+b,0)
}
}
}


import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {createHash} from "node:crypto";
const [original,out,manifest] = process.argv.slice(2);
const sponsor = readFileSync(original,"utf8");
const packed = sponsor.match(/def trapCodesPack : Nat := (0x[0-9a-f]+)/)?.[1];
if(!packed) throw new Error("Missing sponsor trap codes");
const {files,stats} = generateTrap(packed);
const expected = JSON.parse(readFileSync(manifest,"utf8"));
mkdirSync(out,{recursive:true});
for(const f of files){
  const raw = Buffer.from(f.source,"utf8"), sha256 = createHash("sha256").update(raw).digest("hex");
  const match = expected.files.find(x=>x.name === f.name);
  if(!match || match.bytes !== raw.length || match.sha256 !== sha256) throw new Error("Source mismatch "+f.name);
  writeFileSync(out+"/"+f.name+".lean",raw);
}
if(files.length !== expected.files.length || JSON.stringify(stats)!==JSON.stringify(expected.stats))
  throw new Error("Manifest does not match reconstructed physical strip");
console.log(JSON.stringify(stats));
