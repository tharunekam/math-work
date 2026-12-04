"""Produce ordinary Lean proofs for eight n=12 classes from the sparse witness data.
Each local multiplication is checked in the kernel by decide +kernel; no generated
field computation is trusted without an equality in the generic evaluation model.
"""
import json,pathlib
rows=json.loads(pathlib.Path("n12-phi13-witnesses.json").read_text())["rows"]
rel="ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11"
head="""import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Word
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

"""
step="""/-- Composition step for a short, explicitly checked powering chain. -/
theorem phi13_pow_step (ι : ZMod 2 →+* K) (ζ : K) (hζ : """+rel+""")
    (u a b c p q : ℕ) (hp : (phi13WordVal ι ζ u)^p=phi13WordVal ι ζ a)
    (hq : (phi13WordVal ι ζ u)^q=phi13WordVal ι ζ b)
    (hm : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    (phi13WordVal ι ζ u)^(p+q)=phi13WordVal ι ζ c := by
  rw [pow_add,hp,hq]
  exact phi13_mul_words ι ζ hζ a b c hm

"""
pathlib.Path("Phi13Power.lean").write_text(head+step+"end MathFleet.W23.A401119\n")
def witness(row):
    d,b,z=row["d"],row["b"],row["six"]
    s=f"""set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_{d} (ι : ZMod 2 →+* K) (ζ : K) (hζ : {rel}) :
    ∃ b : K, Nonempty (Fin 6 ↪ {{x : K | (x+1)^{d}+x^{d}=b}}) := by
  let V:=phi13WordVal ι ζ
"""
    for i,v in enumerate(z):
        s+=f"  have p{i}_1 : (V {v})^1=V {v} := pow_one _\n"
        e,old=1,v; chain=iter(row["chains"][i])
        for bit in bin(d)[3:]:
            u,w,t=next(chain); assert u==w==old
            s+=f"  have p{i}_{2*e} := phi13_pow_step ι ζ hζ {v} {u} {w} {t} {e} {e} p{i}_{e} p{i}_{e} (by decide +kernel)\n"
            e,old=e*2,t
            if bit=="1":
                u,w,t=next(chain);assert (u,w)==(old,v)
                s+=f"  have p{i}_{e+1} := phi13_pow_step ι ζ hζ {v} {u} {w} {t} {e} 1 p{i}_{e} p{i}_1 (by decide +kernel)\n"
                e,old=e+1,t
        assert e==d and old==row["powers"][i]
    for i in range(0,6,2):
        x,y=z[i:i+2];pw,py=row["powers"][i:i+2]
        s+=f"  have a{i} : V {x}+1=V {y} := by\n    rw [←phi13Word_one ι ζ]\n    exact phi13_add_words ι ζ {x} 1 {y} (by decide +kernel)\n"
        s+=f"  have d{i} : (V {x}+1)^{d}+(V {x})^{d}=V {b} := by\n    rw [a{i}]\n    change (phi13WordVal ι ζ {y})^{d}+(phi13WordVal ι ζ {x})^{d}=phi13WordVal ι ζ {b}\n    rw [p{i+1}_{d},p{i}_{d}]\n    exact phi13_add_words ι ζ {py} {pw} {b} (by decide +kernel)\n"
        s+=f"  have d{i+1} : (V {y}+1)^{d}+(V {y})^{d}=V {b} := by\n    rw [←a{i},CharTwo.add_cancel_right,add_comm,d{i}]\n"
    s+="  let f : Fin 6 → K := !["+",".join(f"V {a}" for a in z)+"]\n"
    s+=f"  have hmem (i : Fin 6) : (f i+1)^{d}+(f i)^{d}=V {b} := by\n    fin_cases i <;> first "+" ".join("| exact d"+str(i) for i in range(6))+"\n"
    nms=[]
    for x,y,inv in row["xor_difference_inverses"]:
        i,j=z.index(x),z.index(y);n=f"ne{i}_{j}";nms.append(n)
        s+=f"  have {n} := phi13_ne_words ι ζ hζ {x} {y} {x^y} {inv} (by decide +kernel) (by decide +kernel)\n"
    s+="  have hinj : Function.Injective f := by\n    intro i j e\n    fin_cases i <;> fin_cases j <;> first\n      | rfl\n"
    for n in nms:s+=f"      | exact False.elim ({n} e)\n      | exact False.elim ({n} e.symm)\n"
    s+=f"  exact ⟨V {b},⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩\n\n"
    return s
modhead=head.replace("import FleetResearch.W23.A401119.Phi13Word","import FleetResearch.W23.A401119.Phi13Power")
for row in rows:
    pathlib.Path(f"Phi13D{row['d']}.lean").write_text(modhead+witness(row)+"end MathFleet.W23.A401119\n")
