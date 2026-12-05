"""Render and independently replay the 17-deletion lower bound on the 50-site complement."""
import argparse
import json
from pathlib import Path
from export import FLAGS, NS, finset, header

PAGE=36


def export(source,out):
    proof=json.loads(source.read_bytes())
    W=set(proof["witness"])
    C=proof["outside"]
    assert len(W)==40 and C==[i for i in range(90) if i not in W]
    rows={}
    idx=0
    for d in range(1,30):
        for a in range(90-3*d):
            sites=[a+j*d for j in range(4)]
            if all(x not in W for x in sites):
                rows[idx]=(32*(a+1)+d,{C.index(x) for x in sites})
            idx+=1
    assert len(rows)==161
    support = "def complement : Finset ℕ := Finset.Icc 1 90 \\ original\n\ntheorem complement_card : complement.card = 50 := by decide +kernel\n"
    (out/"OutsideDomain.lean").write_text(header(["WindowPacking"])+support+f"\nend {NS}\n")
    order=["OutsideDomain"]
    work=[]
    def walk(t,gone,kept,left):
        den=finset([C[i]+1 for i in gone])
        pos=finset([C[i]+1 for i in kept])
        depends={"OutsideDomain"}
        def row(code):
            orig,indices=rows[code]
            assert not indices.intersection(gone)
            return orig,indices-set(kept)
        if t[0]==0:
            assert len(t)==2
            r,remaining=row(t[1]);assert not remaining
            body=f"empty_row (c := {r}) (by decide +kernel)"
        elif t[0]==1:
            pieces=[row(i) for i in t[1:]]
            cols=[x for r,sites in pieces for x in sites]
            assert len(pieces)==left+1 and len(cols)==len(set(cols))
            body=f"matching (rows := {[r for r,_ in pieces]}) (by decide +kernel)"
        else:
            tag,i,on,off=t
            assert tag==2 and i not in gone+kept and left>0 and 0<=i<50
            miss,md=walk(on,[i,*gone],kept,left-1)
            live,ld=walk(off,gone,[i,*kept],left)
            depends.update([md,ld])
            body=f"choose_board_site (x := {C[i]+1}) (by decide +kernel) {miss} {live}"
        n=len(work);label=f"outsideCell{n}"
        module=f"OutsideCells{n//PAGE:03}"
        text=f"theorem {label} : Impossible {left} {pos} {den} complement :=\n  {body}"
        work.append((module,depends-{module},text))
        return label,module
    root,module=walk(proof["tree"],[],[],16)
    assert len(work)==2941
    for i in range(0,len(work),PAGE):
        part=work[i:i+PAGE];name=part[0][0]
        deps=set().union(*(r[1] for r in part))
        (out/(name+".lean")).write_text(header(deps)+"\n\n".join(r[2] for r in part)+f"\nend {NS}\n")
        order.append(name)
    final=header([module])+f"""
theorem omitted_seventeen (T : Finset ℕ) (free : (T : Set ℕ).IsAPOfLengthFree 4) :
    17 ≤ (complement \\ T).card := by
  by_contra! small
  exact {root} T free (by simp) (by simpa using (show (complement \\ T).card ≤ 16 by omega))

theorem outside_le33 (T : Finset ℕ) (inside : T ⊆ Finset.Icc 1 90)
    (free : (T : Set ℕ).IsAPOfLengthFree 4) : (T \\ original).card ≤ 33 := by
  have excluded := omitted_seventeen T free
  have sub : T \\ original ⊆ complement := by
    intro x h
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨inside a,b⟩
  have counts := Finset.card_sdiff_add_card_eq_card sub
  have rest : complement \\ (T \\ original) = complement \\ T := by
    ext x
    simp only [complement,Finset.mem_sdiff]
    tauto
  rw [rest,complement_card] at counts
  omega

end {NS}
"""
    (out/"Outside33.lean").write_text(final)
    order.append("Outside33")
    (out/"outside-plan.json").write_text(json.dumps(order)+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("proof",type=Path)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    export(a.proof,a.out)
