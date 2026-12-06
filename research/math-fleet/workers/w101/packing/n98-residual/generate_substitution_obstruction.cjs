"use strict";
function generate(physicalRoots,rules) {
  const roots=physicalRoots.trim().split(/\s+/),barrier=[2,9,10,11,12,15,20,30,31,36];
  if(roots.length!==11520 || rules.length!==4077 || !roots.every(x=>/^[0-9a-f]+$/.test(x)) ||
     !rules.every(([k,m])=>Number.isSafeInteger(k)&&k>0&&/^[0-9a-f]+$/.test(m)))throw Error("unrecognized archive");
  const bits=barrier.reduce((a,k)=>a|(1n<<BigInt(k-1)),0n),anchor=0x3000000000003c00cf0cccff3n;
  if((anchor&bits)!==bits || roots.some(m=>!(BigInt("0x"+m)&bits)) ||
     rules.some(([k,m])=>barrier.includes(k)&&!(BigInt("0x"+m)&bits)))throw Error("escaped barrier");
  const prelude=`import Std

/-! A finite obstruction to complementing the physical side-196 board. A rule
replaces one label by an entire new inventory. The induction admits arbitrary
finite replacement sequences, including sequences that violate other packing
constraints. The index of a positive label k in a physical mask is k-1. -/
namespace W101.Siss196
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
abbrev Pool := Nat → Prop
def decode (m : Nat) : Pool := fun k => m.testBit (k-1) = true
def barrier : List Nat := [2,9,10,11,12,15,20,30,31,36]
def anchor : Nat := 0x3000000000003c00cf0cccff3
def meets (s : Pool) : Prop := ∃ k, k ∈ barrier ∧ s k
def hits (m : Nat) : Bool := barrier.any (fun k => m.testBit (k-1))
def ruleOK (r : Nat × Nat) : Bool := if r.1 ∈ barrier then hits r.2 else true

private theorem hits_iff (m : Nat) : hits m = true ↔ meets (decode m) := by
  exact List.any_eq_true

def inBlocks {α : Type} (x : α) (blocks : List (List α)) : Prop :=
  ∃ row, row ∈ blocks ∧ x ∈ row

private theorem entry_checked {α : Type} {test : α → Bool} {x : α} {blocks : List (List α)}
    (h : blocks.all (fun row => row.all test) = true) (hx : inBlocks x blocks) : test x = true := by
  obtain ⟨row, hr, hm⟩ := hx
  have good : row.all test = true := List.all_eq_true.mp h row hr
  exact List.all_eq_true.mp good x hm

private theorem anchor_has_barrier : barrier.all (fun k => anchor.testBit (k-1)) = true := by decide +kernel

`;
  function chunks(name,ty,test,entries,size) {
    const names=[],decls=[];
    for(let i=0;i<entries.length;i+=size){
      const n=name+Math.floor(i/size);names.push(n);
      decls.push("private def "+n+" : List "+ty+" := ["+entries.slice(i,i+size).join(",")+"]\n"+
        "private theorem "+n+"_ok : "+n+".all "+test+" = true := by decide +kernel\n");
    }
    decls.push("def "+name+" : List (List "+ty+") := ["+names.join(",")+"]\n"+
      "private theorem "+name+"_ok : "+name+".all (fun row => row.all "+test+") = true := by\n"+
      "  simp only ["+name+",List.all_cons,List.all_nil,"+names.map(n=>n+"_ok").join(",")+",Bool.true_and]\n");
    return decls.join("\n");
  }
  return prelude+chunks("roots","Nat","hits",roots.map(x=>"0x"+x),96)+"\n"+
    chunks("recipes","(Nat × Nat)","ruleOK",rules.map(([p,m])=>"("+p+",0x"+m+")"),96)+`
def substitute (s : Pool) (p kids : Nat) : Pool :=
  fun k => (s k ∧ k ≠ p) ∨ decode kids k

inductive Reach (root : Nat) : Pool → Prop
  | start : Reach root (decode root)
  | step {s : Pool} {p kids : Nat} : Reach root s → s p → inBlocks (p,kids) recipes →
      Reach root (substitute s p kids)

private theorem preserve {s : Pool} {p kids : Nat} (h : meets s)
    (rule : inBlocks (p,kids) recipes) : meets (substitute s p kids) := by
  obtain ⟨k, hb, hs⟩ := h
  by_cases eq : k = p
  · subst k
    have pass : ruleOK (p,kids) = true := entry_checked recipes_ok rule
    have child : hits kids = true := by simpa [ruleOK,hb] using pass
    obtain ⟨j,hj,hk⟩ := (hits_iff kids).mp child
    exact ⟨j,hj,Or.inr hk⟩
  · exact ⟨k,hb,Or.inl ⟨hs,eq⟩⟩

theorem obstruction {root : Nat} {s : Pool} (source : inBlocks root roots)
    (steps : Reach root s) : ∃ k, s k ∧ decode anchor k := by
  have initial : meets (decode root) := (hits_iff root).mp (entry_checked roots_ok source)
  have h : meets s := by
    induction steps with
    | start => exact initial
    | step _ _ rule ih => exact preserve ih rule
  obtain ⟨k,hb,hs⟩ := h
  exact ⟨k,hs,List.all_eq_true.mp anchor_has_barrier k hb⟩

end W101.Siss196
#print axioms W101.Siss196.obstruction
`;
}
module.exports={generate};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const base=path.resolve(__dirname,"../n51-diagonal/free-aspect");
  const roots=fs.readFileSync(path.join(base,"siss/siss21-22-geometric-roots.txt"),"utf8");
  const {rules}=JSON.parse(fs.readFileSync(path.join(base,"physical-macros/verified-archive-recipes.json"),"utf8"));
  fs.writeFileSync(path.join(__dirname,"Siss196Obstruction.lean"),generate(roots,rules));
}
