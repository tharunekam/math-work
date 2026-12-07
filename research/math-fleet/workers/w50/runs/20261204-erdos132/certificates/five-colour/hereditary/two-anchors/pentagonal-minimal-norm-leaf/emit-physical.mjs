export function generate(rows) {
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0));
 const neg=a=>a.map(x=>-x), sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>{const t=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)t[i+j]=(t[i+j]||0)+a[i]*b[j];return t;};
 const X=n=>[...Array(n).fill(0),1],phi=[1,-1,1,-1,1],trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
 const conj=a=>{const b=[];for(let i=0;i<a.length;i++)b[9*i]=a[i];return Array.from({length:b.length},(_,i)=>b[i]||0);};
 const norm=a=>mul(a,conj(a)),tone=add(X(1),X(9)),Dia=sub([1],X(2)),Ds=norm(Dia);
 function quotient(p){let b=trim(p.slice()),q=[];while(b.length>=5){let i=b.length-5,a=b.at(-1);q[i]=a;for(let j=0;j<5;j++)b[i+j]-=a*phi[j];trim(b);}if(b.some(x=>x))throw Error("cyclotomic certificate remainder");return Array.from({length:q.length},(_,i)=>q[i]||0);}
 function exp(a){return a.map((c,i)=>c?("("+c+":ℂ)"+(i?"*u^"+i:"")):"").filter(Boolean).join("+")||"0";}
 const lin=p=>"linear_combination ("+exp(quotient(p))+")*relation";
 let s="import Mathlib\n\nnamespace Erdos132.PentagonalLeaf\nopen scoped ComplexConjugate\nset_option maxHeartbeats 0\n\n";
 s+=`theorem field_data {u : ℂ} (prim : IsPrimitiveRoot u 10) (small : ‖1-u^2‖^2<2) :
    u^4-u^3+u^2-u+1=0 ∧ conj u=u^9 ∧
    ∃t : ℝ, 1<t ∧ t<2 ∧ u+u^9=(t:ℂ) := by
  have order10:=prim.pow_eq_one
  have f : (u^5-1)*(u^5+1)=0 := by linear_combination order10
  have fifth : u^5+1=0:=(mul_eq_zero.mp f).resolve_left
    (sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
  have nz : u+1≠0 := by
    intro h
    apply prim.pow_ne_one_of_pos_of_lt (k:=2) (by decide) (by decide)
    linear_combination (u-1)*h
  have rf : (u+1)*(u^4-u^3+u^2-u+1)=0 := by linear_combination fifth
  have relation:=(mul_eq_zero.mp rf).resolve_left nz
  have un:=Complex.norm_eq_one_of_pow_eq_one order10 (by decide:10≠0)
  have nu : u≠0:=by intro e;simp [e] at un
  have bar : conj u=u^9 := by
    rw [←Complex.inv_eq_conj un]
    apply mul_right_cancel₀ nu
    rw [inv_mul_cancel₀ nu,←pow_succ]
    exact order10.symm
  let t : ℝ:=2*u.re
  have trace : u+u^9=(t:ℂ) := by
    rw [←bar];apply Complex.ext <;> simp [t] <;> ring
  have cf : (u+u^9)^2-(u+u^9)-1=0 := by
    `+lin(sub(sub(mul(tone,tone),tone),[1]))+`
  rw [trace] at cf
  have poly : t^2-t-1=0:=by exact_mod_cast cf
  have cd : (1-u^2)*conj (1-u^2)+(u+u^9)=3 := by
    simp only [map_sub,map_one,map_pow,bar]
    `+lin(sub(add(Ds,tone),[3]))+`
  rw [Complex.mul_conj',trace] at cd
  have val : ‖1-u^2‖^2+t=3:=by exact_mod_cast cd
  refine ⟨relation,bar,t,by linarith,?_,trace⟩
  nlinarith [sq_nonneg (t-2)]
`;
 s+=`\nprivate theorem real_gap {x y : ℂ} {t : ℝ} (h : 2*(x*conj x-y*conj y)=(t:ℂ)) :
    2*(‖x‖^2-‖y‖^2)=t := by
  rw [Complex.mul_conj',Complex.mul_conj'] at h
  exact_mod_cast h
`;
 const use=(family,at,k)=>{
  const [a,b]=at.gap, site=at.at,Z=({O:"0",A:"1",B:"u^2"})[site],D=({O:[],A:[1],B:X(2)})[site];
  let q=sub(family==="first"?X(k):add(X(1),X(k)),D),str=family==="first"?"u^"+k+"-"+Z:"(u+u^"+k+")-"+Z;
  const scaled=sub(mul([2],sub(norm(q),Ds)),add([a-b],mul([2*b],tone)));
  const bound=({O:" origin",A:" first",B:" last"})[site].trim();
  return "  · have cert : 2*(("+str+")*conj ("+str+")-(1-u^2)*conj (1-u^2))=("+String(a-b)+":ℂ)+("+String(2*b)+":ℂ)*(u+u^9) := by\n      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]\n      "+lin(scaled)+"\n    rw [trace] at cert\n    have gap : 2*(‖"+str+"‖^2-‖1-u^2‖^2)=("+String(a-b)+":ℝ)+("+String(2*b)+":ℝ)*t := real_gap (by push_cast;exact cert)\n    have cap := "+bound+"\n    norm_num at cap\n    norm_num at gap\n    exfalso\n    linarith\n";
 };
 s+=`\ntheorem three_directions {u : ℂ} (prim : IsPrimitiveRoot u 10) (small : ‖1-u^2‖^2<2)
    (k : Fin 10) (first : ‖u^k.val-1‖^2≤‖1-u^2‖^2) (last : ‖u^k.val-u^2‖^2≤‖1-u^2‖^2) :
    k.val=0 ∨ k.val=1 ∨ k.val=2 := by
  obtain ⟨relation,bar,t,lo,hi,trace⟩:=field_data prim small
  fin_cases k
`;
 for(let k=0;k<10;k++)s+=k<3?"  · decide\n":use("first",rows.first_far.find(q=>q.k===k),k);
 s+=`\ntheorem leaf_step {u : ℂ} (prim : IsPrimitiveRoot u 10) (small : ‖1-u^2‖^2<2)
    (k : Fin 10) (origin : ‖u+u^k.val-0‖^2≤‖1-u^2‖^2)
    (first : ‖u+u^k.val-1‖^2≤‖1-u^2‖^2) (last : ‖u+u^k.val-u^2‖^2≤‖1-u^2‖^2) : k.val=6 := by
  obtain ⟨relation,bar,t,lo,hi,trace⟩:=field_data prim small
  fin_cases k
`;
 for(const q of rows.third_neighbor_outgoing)s+=q.k===6?"  · rfl\n":use("leaf",q.first_exclusion,q.k);
 s+="\nend Erdos132.PentagonalLeaf\n#print axioms Erdos132.PentagonalLeaf.field_data\n#print axioms Erdos132.PentagonalLeaf.three_directions\n#print axioms Erdos132.PentagonalLeaf.leaf_step\n";return s;
}