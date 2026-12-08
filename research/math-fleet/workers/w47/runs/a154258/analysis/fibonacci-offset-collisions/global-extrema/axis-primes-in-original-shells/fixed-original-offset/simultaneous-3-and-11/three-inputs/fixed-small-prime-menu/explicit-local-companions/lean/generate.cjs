function localCompanionLean(root,positive,pack,menu){
 const mod=(a,n)=>(a%n+n)%n;function pow(a,e,n){let r=1n;while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n}return r}function inv(a,n){let x=1n,y=0n,b=n;a=mod(a,n);while(b){const t=a/b;[a,b]=[b,a%b];[x,y]=[y,x-t*y]}if(a!==1n)throw Error("unit");return mod(x,n)}const bs=(n,expr)=>"(lowBits "+n.toString(2).length+" ("+expr+"))";
 let o=["import KnownOrder","","set_option maxHeartbeats 0","set_option maxRecDepth 1200000","namespace A154258.LocalCompanion","open A154258.KernelPratt A154258.Pocklington","","def m : ℕ := "+root.n,"def p : ℕ := "+positive.n,"def B : ℕ := p + 48","def alternate : ℕ := m^2 - 48",""];
 for(const [name,r]of [["m",root],["p",positive]]){const n=BigInt(r.n),ell=BigInt(r.ell),k=BigInt(r.k),F=ell**BigInt(r.e),w=pow(BigInt(r.base),k,n),u=inv(pow(w,F/ell,n)-1n,n),label=ell+"^"+r.e;o.push("theorem "+name+"_prime : "+name+".Prime := by","  apply prime_of_large_order (F := "+label+") (by decide +kernel) (by decide +kernel)","    (by decide +kernel) ("+w+" : ZMod "+name+")","  · exact power_one "+bs(F,label)+" (by decide +kernel) (by decide +kernel)","  · intro q hq divides","    have eq : q = "+ell+" := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime "+ell+")).mp","      (hq.dvd_of_dvd_pow divides)","    subst q","    exact unit_check "+name+" "+w+" (("+label+")/"+ell+") "+u,"      "+bs(F/ell,"("+label+")/"+ell)+" (by decide +kernel) (by decide +kernel)","")}
 o.push("#print axioms m_prime","#print axioms p_prime","end A154258.LocalCompanion");const n=BigInt(root.n)**2n-48n;
 const c=`import CompanionOrders

set_option maxHeartbeats 0
set_option maxRecDepth 1200000
namespace A154258.LocalCompanion
open A154258.KernelPratt A154258.Pocklington

theorem alternate_composite : ¬ alternate.Prime := by
  have witness : ¬ ((2 : ZMod alternate)^(alternate-1) = 1) := by
    exact power_ne_one `+bs(n-1n,"alternate-1")+` (by decide +kernel) (by decide +kernel)
  intro prime
  letI : Fact alternate.Prime := ⟨prime⟩
  have nz : (2 : ZMod alternate) ≠ 0 := by decide +kernel
  exact witness (ZMod.pow_card_sub_one_eq_one nz)

theorem locally_the_same (k : ℕ) (hpos : 0 < k) (hk : k ≤ 1402) : m^2 % k = B % k := by
  have finite : ∀ t : Fin 1403, t.val = 0 ∨ m^2 % t.val = B % t.val := by decide +kernel
  rcases finite ⟨k,by omega⟩ with zero|eq
  · exact False.elim ((Nat.ne_of_gt hpos) zero)
  · exact eq

def prescribed : List (ℕ × ℕ × ℕ) := [`+pack.designated_exact_least_factors.filter(z=>z[1]).map(([d,l])=>{const row=menu.rows.find(z=>z.d===d);return"("+[row.h,row.u,l].join(",")+")"}).join(",")+`]

def LeastOnce (C : ℕ) (row : ℕ × ℕ × ℕ) : Prop :=
  let q := row.2.2
  let residual := C + row.1 - row.2.1
  q.Prime ∧ residual % (q^2) = q ∧
    ∀ a : Fin q, 1 < a.val → residual % a.val ≠ 0

instance (C : ℕ) (row : ℕ × ℕ × ℕ) : Decidable (LeastOnce C row) := by
  unfold LeastOnce
  infer_instance

theorem all_prescribed_factors (row : ℕ × ℕ × ℕ) (mem : row ∈ prescribed) :
    LeastOnce (m^2) row ∧ LeastOnce B row := by
  have verified : prescribed.all (fun a => decide (LeastOnce (m^2) a ∧ LeastOnce B a)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp verified row mem)

#print axioms alternate_composite
#print axioms locally_the_same
#print axioms all_prescribed_factors
end A154258.LocalCompanion
`;
 const g=`import CompanionOrders
import GapFortyEight

set_option maxHeartbeats 0
set_option maxRecDepth 1200000
namespace A154258.LocalCompanion

theorem original_two_labels :
    p.Prime ∧ Odd p ∧
    (Odd (Nat.fib 10) ∨ Odd (Nat.fib 3)) ∧ (Odd (Nat.fib 9) ∨ Odd (Nat.fib 5)) ∧
    p + Nat.fib 10 + (Nat.fib 3)^2 = B + 11 ∧
    p + Nat.fib 9 + (Nat.fib 5)^2 = B + 11 ∧
    (∀ i j, p + Nat.fib i ≠ B + Nat.fib j) ∧
    (∀ i j, p + (Nat.fib i)^2 ≠ B + (Nat.fib j)^2) := by
  refine ⟨p_prime,by decide +kernel,Or.inl (by decide),Or.inr (by decide),
    by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i j eq
    unfold B at eq
    exact A154258.GapFortyEight.no_fibonacci_difference i j (by omega)
  · intro i j eq
    unfold B at eq
    exact A154258.GapFortyEight.no_fibonacci_square_difference i j (by omega)

#print axioms original_two_labels
end A154258.LocalCompanion
`;const orders=o.join("\n")+"\n";const i=orders.indexOf("def m :"),j=orders.indexOf("theorem m_prime"),k=c.indexOf("theorem alternate_composite"),l=c.indexOf("theorem locally_the_same");
 const data=orders.slice(0,j)+"end A154258.LocalCompanion\n";
 const ferm=c.slice(0,k).replace("import CompanionOrders","import CompanionData")+c.slice(k,l)+"#print axioms alternate_composite\nend A154258.LocalCompanion\n";
 return{"CompanionData.lean":data,"CompanionFermat.lean":ferm,"CompanionOrders.lean":orders.slice(0,i).replace("import KnownOrder","import CompanionData")+orders.slice(j),"CompanionComposites.lean":c.slice(0,k).replace("import CompanionOrders","import CompanionOrders\nimport CompanionFermat")+c.slice(l),"CompanionGeometry.lean":g}}
module.exports={localCompanionLean};
