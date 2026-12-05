"""Use the bit-parallel soundness theorem to package all target rows in disjoint kernel groups."""
import json,re,sys
from pathlib import Path
from hashlib import sha256
def emit(previous,generic,report,out):
    source=previous.read_text();env=json.loads(report.read_text())
    base=env["input_rows"];L=env["learned_rows"];group=env["group"];end=base+L
    gen=generic.read_text();gen=gen[gen.index('namespace W138Parallel'):]
    source=source.replace('namespace W93Proof\n',gen+'\nnamespace W93Proof\n',1)
    start=source.index('abbrev PoolRow');final=source.index('end W93Proof',start)
    # Both bounded and fixed-value sources use the same W93 literal and pool decoders up to here.
    c="""
def Slice (a b : Nat) := ∀ i, a ≤ i → i < b →
  ∀ p : Nat → Prop, (∀ v, p v → ¬p (opp v)) →
    (∀ j < i, W93Rup.Satisfied p (db j)) → W93Rup.Satisfied p (db i)
theorem joinSlices {a b c : Nat} (h : Slice a b) (l : Slice b c) : Slice a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact h i ha hb
  · exact l i (by omega) hc
"""
    # 2048 entries cover all codes (667 physical variables).
    c+="""
theorem groupSlice (a n g : Nat)
    (h : W138Parallel.GroupOK db opp a n 2048 32 (pool g)) : Slice a (a+n) := by
  intro i ha hi p hop prev
  have hk : i-a < n := by omega
  have he : a+(i-a) = i := by omega
  simpa only [W138Parallel.Satisfied, W93Rup.Satisfied, he] using (W138Parallel.consequence (p := p) (db := db) (opp := opp) (a := a) (k := i-a) (n := n) (pool := pool g) (nvars := 2048) (fuel := 32) hk hop
    (fun j hj => prev j (by simpa only [he] using hj)) h)
"""
    nodes=[]
    for gi,a in enumerate(range(base,end,group)):
        b=min(a+group,end)
        name=f"pal{gi}"
        c+=(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
            f"def {name} : PLift (Slice {a} {b}) := ⟨groupSlice {a} {b-a} {gi} (by decide +kernel)⟩\n")
        nodes.append((a,b,f'{name}.down'))
    cnt=0
    while len(nodes)>1:
        nxt=[]
        for j in range(0,len(nodes),2):
            if j+1==len(nodes):nxt.append(nodes[j]);continue
            a,m,lo=nodes[j];m1,b,hi=nodes[j+1];assert m1==m
            name=f'pl{cnt}';cnt+=1;c+=f'theorem {name} : Slice {a} {b} := joinSlices {lo} {hi}\n';nxt.append((a,b,name))
        nodes=nxt
    root=nodes[0][2]
    c+=f"""theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬p (opp l))
    (inputs : ∀ j, j < {base} → W93Rup.Satisfied p (db j)) : False := by
  have allRows : ∀ i, i ≤ {end-1} → W93Rup.Satisfied p (db i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro bound
      by_cases low : i < {base}
      · exact inputs i low
      · exact {root} i (by omega) (by omega) p hop (fun j hj => ih j hj (by omega))
  have last := allRows {end-1} (by decide)
  have he : db {end-1} = [] := by decide +kernel
  rw [he] at last
  obtain ⟨v,hv,_⟩ := last
  simp at hv
"""
    source=source[:start]+c+source[final:]
    out.write_text(source);print('candidate bytes',out.stat().st_size,'sha256',sha256(out.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':emit(*map(Path,sys.argv[1:5]))
