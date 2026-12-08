"use strict";
const fs=require("node:fs"),path=require("node:path");
const {generate}=require("../../../six-spoke-shearer/reconstructed-inputs/affine-primality/generate-lean-links.js");
const f=n=>{let a=0n,b=1n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a;};
function emitProofs(roots,certificates,emit){
 const m=roots.find(x=>x.B===16).m,checks=[],infos=[];
 for(const c of certificates){
   const info=generate(c,emit,"Escape16Prime"+c.index);
   infos.push(info);
   for(const z of c.targets){if(BigInt(c.prime)+f(z.s)+f(z.t)**2n!==BigInt(m)**2n+BigInt(z.u))throw Error("wrong witness");
     checks.push({...z,prime:c.prime,thm:info.finalTheorem});}
 }
 checks.sort((a,b)=>a.u-b.u);
 if(checks.length!==11||new Set(checks.map(x=>x.u)).size!==11)throw Error("wrong target coverage");
 const menu="["+checks.map(z=>z.u).join(",")+"]";
 let lean=infos.map(x=>"import "+x.finalModule).join("\n")+"\nimport CertifiedProthRoots\n\n";
 lean+="namespace A154258.ObstructedShell\n\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\n";
 lean+=`def survives (m n : ℕ) : Prop :=
  ∃ r s t : ℕ, r ≠ m^2 ∧ 3≤r ∧ Odd r ∧ 1<s ∧ 1<t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r+Nat.fib s+(Nat.fib t)^2=n ∧
    ∀ d : ℕ, 1<d → d<r → d∣r → m≤d

private theorem from_prime {m n r s t : ℕ} (hr : r.Prime) (ne : r≠m^2) (sz : 3≤r)
    (od : r%2=1) (hs : 1<s) (ht : 1<t)
    (par : Nat.fib s % 2=1 ∨ Nat.fib t % 2=1) (eqn : r+Nat.fib s+(Nat.fib t)^2=n) :
    survives m n := by
  have to_odd : ∀ q : ℕ, q%2=1 → Odd q := by
    intro q h
    exact ⟨q/2, by omega⟩
  refine ⟨r,s,t,ne,sz,to_odd _ od,hs,ht,par.imp (to_odd _) (to_odd _),eqn,?_⟩
  intro d lo hi dvd
  rcases hr.eq_one_or_self_of_dvd d dvd with he | he <;> omega

`;
 lean+="private theorem represented (u : ℕ) (hu : u ∈ ("+menu+" : List ℕ)) : survives "+m+" ("+m+"^2+u) := by\n";
 lean+="  simp at hu\n  rcases hu with "+checks.map(()=>"rfl").join(" | ")+"\n";
 for(const c of checks)lean+="  · exact @from_prime "+m+" ("+m+"^2+"+c.u+") "+c.prime+" "+c.s+" "+c.t+" "+c.thm+" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n";
 lean+=`
/-- Every eligible original offset through 16 at this prime square satisfies the original H2 conclusion. -/
theorem all_eligible_small_offsets (i j : ℕ) (hi : 1 < i) (hj : 1 < j)
    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j)) (bound : Nat.fib i+(Nat.fib j)^2 ≤ 16) :
    survives ${m} (${m}^2+(Nat.fib i+(Nat.fib j)^2)) := by
  have small_i : i<8 := by
    by_contra no
    have le := Nat.fib_mono (show 8≤i by omega)
    have h8 : Nat.fib 8=21 := by decide
    rw [h8] at le
    omega
  have small_j : j<6 := by
    by_contra no
    have le := Nat.fib_mono (show 6≤j by omega)
    have h6 : Nat.fib 6=8 := by decide
    rw [h6] at le
    have sq := Nat.pow_le_pow_left le 2
    omega
  have par : Nat.fib i%2=1 ∨ Nat.fib j%2=1 := by
    rcases eligible with ⟨k,h⟩ | ⟨k,h⟩ <;> omega
  have table : ∀ x : Fin 8, ∀ y : Fin 6, 1<x.val → 1<y.val →
      (Nat.fib x.val%2=1 ∨ Nat.fib y.val%2=1) →
      Nat.fib x.val+(Nat.fib y.val)^2≤16 →
      (Nat.fib x.val+(Nat.fib y.val)^2) ∈ (${menu} : List ℕ) := by decide
  exact represented _ (table ⟨i,small_i⟩ ⟨j,small_j⟩ hi hj par bound)

theorem certified_input_and_all_witnesses :
    Nat.Prime ${m} ∧ ∀ i j : ℕ, 1 < i → 1 < j →
      (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) → Nat.fib i+(Nat.fib j)^2≤16 →
      survives ${m} (${m}^2+(Nat.fib i+(Nat.fib j)^2)) :=
  ⟨A154258.CertifiedProth.obstruction_root_16_prime, all_eligible_small_offsets⟩

end A154258.ObstructedShell
`;
 emit("Obstruction16FullH2.lean",lean);
 return {roots:infos,actual_inputs:checks.length,final:"Obstruction16FullH2",
         exports:["A154258.ObstructedShell.all_eligible_small_offsets","A154258.ObstructedShell.certified_input_and_all_witnesses"]};
}
module.exports={emitProofs};
if(require.main===module){
 const dest=process.argv[2];fs.mkdirSync(dest,{recursive:true});
 const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
 const info=emitProofs(read("proth-simultaneous.json"),read("strong-elliptic-competitors-B16.json"),(n,s)=>fs.writeFileSync(path.join(dest,n),s));
 fs.writeFileSync(path.join(dest,"manifest.json"),JSON.stringify(info,null,2)+"\n");
}
