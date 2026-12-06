"use strict";
const fs=require("node:fs");

function renderFuel(path, usePrimeModule=false) {
 const head=String.raw`import MathFleet.W406.NecessaryCutoff
import MathFleet.W114.WitnessDerives

/-! A lower bound on the fuel of every witness for TheBarLab's finite prime-47
state. The concrete implications follow by disjoint horizon-independent charges,
Mersenne primes and the canonical strict budget. W43, W36 and W114 contributed
the existing witness construction. -/
open Finset
namespace MathFleet.W406.UnavoidableDepth
open MathFleet.W114 MathFleet.W406.ForcedForest
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem pricesNonnegative {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) :
    0 ≤ rate ∧ ∀ f∈X, 0 ≤ cost f := by
  obtain ⟨_,hH,_,hr,hc,_,_,_,_⟩ := row
  have pos : (0:ℚ) < (H:ℚ)-1 := by
    apply sub_pos.mpr
    exact_mod_cast (show (1:ℕ) < H by omega)
  have floor : (0:ℚ) ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) pos.le
  exact ⟨floor.trans hr,fun f hf => floor.trans (hc f hf)⟩

private theorem nonnegativeTail {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) :
    (0:ℚ) ≤ 8/(3*((2:ℚ)^e-2)) := by
  obtain ⟨he,_,_,_,_,_,_,_,_⟩ := row
  have large : (2:ℚ)^1 ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : (0:ℚ) ≤ 2^e-2 := by simpa only [pow_one,sub_nonneg] using large
  positivity

private theorem edgeAt {F : Family} {b c D z k j p : ℕ} {X U : Finset ℕ}
    (h : Edges F b c D X z) (hU : U ∈ X.powerset) (hk : 1 ≤ k) (hj : j ≤ c)
    (pow : 2^k ≤ p+1) (value : candidate k j U = p)
    (lower : b < p) (upper : p < z) (prime : Nat.Prime p)
    (outside : p ∉ ({23,137,547} : Finset ℕ)) :
    F p (c-j) (D*2^k) (insert p (X \ U)) := by
  let ki : Fin ((z+1).log2+1) := ⟨k,Nat.lt_succ_of_le
    ((Nat.le_log2 (Nat.succ_ne_zero z)).2 (le_trans pow (by omega)))⟩
  let ji : Fin (c+1) := ⟨j,by omega⟩
  have out := h ki ji U hU
  dsimp only at out
  change 1 ≤ k → b < candidate k j U → candidate k j U < z →
    Nat.Prime (candidate k j U) → candidate k j U ∉ ({23,137,547}:Finset ℕ) →
    F (candidate k j U) (c-j) (D*2^k) (insert (candidate k j U) (X \ U)) at out
  rw [value] at out
  exact out hk lower upper prime outside
`;
 const fin=X=>X.length?"{"+X.join(",")+"}":"∅";
 const primes=new Set();
 for(const {threshold:t,child} of path) if(t) {
   if(t.mersenne!==null)primes.add(String((1n<<BigInt(t.mersenne))-1n));
   for(const p of t.charges)primes.add(p.q);
   if(child)primes.add(String(child.b));
 }
 const proofPrimes=[...primes].sort((v,w)=>BigInt(v)<BigInt(w)?-1:1)
   .map(p=>"private theorem p"+p+" : Nat.Prime "+p+" := by decide +kernel").join("\n");
 let blocks=[];
 const args=s=>[s.b,s.c,s.D,fin(s.X)].join(" ");
 const rat=p=>"(2/("+p+"-1):ℚ)";
 for(let i=0;i<path.length-1;i++) {
   const {state:s,threshold:t,child:y}=path[i],q=t.q,e=t.mersenne,cs=t.charges;
   let rem=BigInt(y.b)+1n,k=0,j=0;while(rem%2n===0n){k++;rem/=2n}
   while(rem%3n===0n){j++;rem/=3n}
   const used=s.X.filter(f=>{if(rem%BigInt(f)!==0n)return false;rem/=BigInt(f);return true});
   if(rem!==1n||BigInt(y.D)!==(BigInt(s.D)<<BigInt(k))||y.c!==s.c-j)throw Error("Bad path");
   const tail=e?"(8/(3*((2:ℚ)^"+e+"-2)))":"(0:ℚ)";
   const sum=cs.length?cs.map(p=>rat(p.q)).join(" + "):"(0:ℚ)";
   const X=fin(s.X),U=fin(used),Y=fin(y.X);
   const lines=[
     "private theorem step"+i+" {l : ℕ} (start : Derives (l+1) "+args(s)+") :",
     "    Derives l "+args(y)+" := by",
     "  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩",
     "  · exact False.elim ((by decide +kernel : ¬ 2*(3^("+s.c+"+1)*(∏ f∈("+X+":Finset ℕ),f)) ≤ "+s.D+") stop)",
     "  have tail (small : z ≤ "+q+") : "+tail+" ≤ 8/(3*((2:ℚ)^e-2)) := by",
     e?"    exact mersennePrice (m:="+e+") row (le_trans small (by decide +kernel)) p"+((1n<<BigInt(e))-1n)+" (by decide +kernel)":"    exact nonnegativeTail row",
     "  have charge (small : z ≤ "+q+") : "+sum+" ≤ ("+s.c+":ℚ)*rate + ∑ f∈("+X+":Finset ℕ),cost f := by",
     "    obtain ⟨rn,cn⟩ := pricesNonnegative row"
   ];
   for(const f of s.X)lines.push("    have h"+f+" := cn "+f+" (by decide)");
   for(const a of cs)lines.push(
     "    have a"+a.q+" := ForcedPrice.horizonFree (k:="+a.k+") (j:="+a.j+") (q:="+a.q+") (U:="+fin(a.U)+")",
     "      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))",
     "      p"+a.q+" "+(a.j?"(Or.inl (by decide))":"(Or.inr ⟨"+a.U[0]+",by decide⟩)"));
   lines.push("    norm_num [Finset.sum_insert] "+(cs.length?"at "+cs.map(a=>"a"+a.q).join(" ")+" ⊢":""),
     "      <;> linarith only ["+["rn",...s.X.map(f=>"h"+f),...cs.map(a=>"a"+a.q)].join(",")+"]",
     "  have cut : "+q+" < z := cutoffFromBudget row tail charge (by decide +kernel)",
     "  have out := edgeAt (k:="+k+") (j:="+j+") (p:="+y.b+") (U:="+U+") edges",
     "    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)",
     "    (by decide) (by omega) p"+y.b+" (by decide)",
     "  rw [show ("+Y+":Finset ℕ) = insert "+y.b+" (("+X+":Finset ℕ) \\ ("+U+":Finset ℕ)) by decide]",
     "  exact out","");
   blocks.push(lines.join("\n"));
 }
 for(let i=path.length-1;i>=0;i--){
   const s=path[i].state,n=path.length-i;
   blocks.push("private theorem lower"+i+" {l : ℕ} (w : Derives l "+args(s)+") : "+n+" ≤ l := by\n"+
       "  cases l with\n  | zero => exact False.elim w\n  | succ t => "+(n===1?"omega":"exact Nat.succ_le_succ (lower"+(i+1)+" (step"+i+" w))")+"\n");
 }
 return (usePrimeModule?"import MathFleet.W406.PathPrimes\n":"")+head+"\n"+(usePrimeModule?"open MathFleet.W406.PathPrimes":proofPrimes)+"\n\n"+blocks.join("\n")+
   "\ntheorem minimumFuel {l : ℕ} (w : HasWitness l "+args(path[0].state)+") : "+path.length+" ≤ l :=\n"+
   "  lower0 (hasWitness_derives w)\n\nend MathFleet.W406.UnavoidableDepth\n";
}
module.exports={renderFuel};
if(require.main===module)fs.writeFileSync(process.argv[3],renderFuel(JSON.parse(fs.readFileSync(process.argv[2],"utf8")).path));
