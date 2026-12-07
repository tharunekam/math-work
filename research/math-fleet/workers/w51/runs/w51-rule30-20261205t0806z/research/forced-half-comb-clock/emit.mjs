import {catalogue} from "./audit.mjs";
import {readFileSync} from "node:fs";

function tableSources(entries){
  const table=[],n=8,bits=24;for(let j=0;j<entries.length;j+=n){let s=0n;for(let i=0;i<n;i++)s+=BigInt(entries[j+i])<<BigInt(bits*i);table.push("0x"+s.toString(16));}
  function fork(a,b,indent){if(b===a+1)return indent+table[a];const m=(a+b)>>1;return indent+"if n<"+m+" then\n"+fork(a,m,indent+"  ")+"\n"+indent+"else\n"+fork(m,b,indent+"  ");}
  const files={};
  files.W51CombTable="import W51CombCertificate\n\nnamespace W51.CanonicalComb\n\nprivate def chunk (n : Nat) :=\n"+fork(0,table.length,"  ")+"\n\ndef record (n : Nat) := ((chunk (n/8)) >>> (24*(n%8))) % (2^24)\n\ntheorem origin : state record 0=0 := by decide +kernel\n\n#print axioms origin\nend W51.CanonicalComb\n";
  for(let g=0;g<4;g++){
    const lo=256*g,hi=lo+256;
    let lines=["import W51CombTable","","namespace W51.CanonicalComb",""];
    for(let j=lo;j<hi;j+=32)lines.push("set_option maxRecDepth 32768 in","set_option maxHeartbeats 0 in","private theorem page"+j+" : ∀ k : Fin 32, Checked record ("+j+"+k.val) := by decide +kernel","");
    lines.push("theorem part"+g+" (i : Nat) (lo : "+lo+"≤i) (hi : i<"+hi+") : Checked record i := by");
    for(let j=lo;j<hi;j+=32)lines.push("  by_cases h"+j+" : i<"+(j+32),"  · have s := page"+j+" ⟨i-"+j+",by omega⟩","    simpa only [show "+j+"+(i-"+j+")=i by omega] using s");
    lines.push("  omega","","#print axioms part"+g,"end W51.CanonicalComb","");files["W51CombPart"+g]=lines.join("\n");
  }
  files.W51CombExact=`import W51CombPart0
import W51CombPart1
import W51CombPart2
import W51CombPart3

namespace W51.CanonicalComb

theorem all_rows (i : Nat) (bound : i<1024) : Checked record i := by
  by_cases a : i<256
  · exact part0 i (by omega) a
  by_cases b : i<512
  · exact part1 i (by omega) b
  by_cases c : i<768
  · exact part2 i (by omega) c
  exact part3 i (by omega) bound

def excess (q : Nat) := delay record (q%1024)

/-- The first actual canonical R2.H2 witness for every finite seven-spaced western row. -/
theorem exact_first (q : Nat) (u : Nat → Nat → Bool) (law : Law u) (initial : ∀ j, u 0 j=seed q j) :
    FirstHit u (7*q+excess q) := first_from_certificate record origin all_rows q u law initial

/-- Direct specialization of the two forced-half equations as written in R2.H2. -/
theorem canonical_instance (q : Nat) (w : Nat → Bool) (X : Nat → Nat → Bool)
    (driver : ∀ t, w t=clock t) (initial : ∀ j, X 0 j=seed q j)
    (edge : ∀ t, X (t+1) 0=xor (X t 1) (X t 0 || w t))
    (inside : ∀ t j, X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) :
    (w (7*q+excess q)=true ∧ X (7*q+excess q) 0=w (7*q+excess q+1)) ∧
    ∀ t < 7*q+excess q, ¬ (w t=true ∧ X t 0=w (t+1)) := by
  have convert (a b c : Bool) : xor a (b || c)=W51.Rule30Line.rule a b c := by
    cases a <;> cases b <;> cases c <;> rfl
  have law : Law X := by
    constructor
    · intro t
      rw [edge,driver,convert]
    · intro t j
      rw [inside,convert]
  simpa only [FirstHit,Hit,driver] using exact_first q X law initial

theorem sharp_excess (q : Nat) : excess q ≤ 17 ∧ (excess q=17 ↔ q%1024=202 ∨ q%1024=586) := by
  have e := all_rows (q%1024) (by omega)
  exact ⟨e.2.1,e.2.2.1⟩

theorem sharp_infinitely (k : Nat) :
    FirstHit (western (seed (1024*k+202))) (7*(1024*k+202)+17) := by
  have c := exact_first (1024*k+202) (western (seed (1024*k+202))) (western_law _) (fun _ => rfl)
  have e := (sharp_excess (1024*k+202)).2.mpr (Or.inl (by omega))
  simpa only [e] using c

/-- Each candidate shift up to 1023 fails on an explicit finite table entry.
The 1024-step shift itself is a period by the definition of excess. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem primitive : ∀ p : Fin 1024, 0<p.val →
    ∃ i : Fin 1024, excess (i.val+p.val) ≠ excess i.val := by decide +kernel

theorem least_period : (∀ q, excess (q+1024)=excess q) ∧
    ∀ p, 0<p → p<1024 → ∃ q, excess (q+p)≠excess q := by
  constructor
  · intro q
    simp only [excess,show (q+1024)%1024=q%1024 by omega]
  · intro p positive small
    obtain ⟨i,h⟩ := primitive ⟨p,small⟩ positive
    exact ⟨i.val,h⟩

#print axioms exact_first
#print axioms canonical_instance
#print axioms sharp_excess
#print axioms sharp_infinitely
#print axioms least_period
end W51.CanonicalComb
`;
  return files;
}

for (const [name,text] of Object.entries(tableSources(catalogue()))) {
  const actual=readFileSync(new URL("./"+name+".lean",import.meta.url),"utf8").replaceAll("\r\n","\n");
  if(actual!==text)throw Error("Finite proof source differs: "+name);
}
