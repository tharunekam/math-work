"""Replace the verified group witnesses by keyed Lean rows and check every field."""
import hashlib, json, re, sys
from pathlib import Path
source,fixture,out=map(Path,sys.argv[1:])
def object_id(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\x00" + b).hexdigest()
source_bytes=source.read_bytes()
assert object_id(source_bytes) in {"71865178a3f532f3e83ec2ab9d942be2bc8d41d9","e1f701a717e7056e12cade60bf8c10cc3c54460d","184fa418f29133b654cadd3b5648d4e8dc0e2e86"}
fixture_bytes=fixture.read_bytes();assert object_id(fixture_bytes)=="e162822112ab0fdbd33f63186889384d7b800bb1"
groups={g["m"]:g["rows"] for g in json.loads(fixture_bytes)["groups"]}
text=source_bytes.decode()
i=text.index("structure Group where");j=text.index("def groupHit",i)
text=text[:i]+"""structure Group where
  m : ℕ
  mask : ℕ
  entries : List (ℕ × Witness)

def rowMask : List (ℕ × Witness) → ℕ
  | [] => 0
  | row :: rest => (2^row.1) ||| rowMask rest

private theorem row_of_mask {u : ℕ} {rows : List (ℕ × Witness)}
    (bit : (rowMask rows).testBit u=true) : ∃ w, (u,w) ∈ rows := by
  induction rows with
  | nil => simp [rowMask] at bit
  | cons a rest ih =>
    obtain ⟨r,w⟩ := a
    simp only [rowMask,Nat.testBit_or,Nat.testBit_two_pow] at bit
    rcases Bool.or_eq_true_iff.mp bit with here|later
    · have eqn : r=u := of_decide_eq_true here
      subst u
      exact ⟨w,List.mem_cons_self⟩
    · obtain ⟨v,mem⟩ := ih later
      exact ⟨v,List.mem_cons_of_mem _ mem⟩

def groupValid (g : Group) : Bool :=
  decide (rowMask g.entries=g.mask) && g.entries.all (fun row => closes g.m row.1 row.2)

"""+text[j:]
i=text.index("  obtain ⟨pm,all⟩ := Bool.and_eq_true_iff.mp validity",text.index("theorem group_sound"))
j=text.index("  obtain ⟨w0,wp⟩",i)
text=text[:i]+"""  obtain ⟨pm,all⟩ := Bool.and_eq_true_iff.mp validity
  have mask_ok : rowMask g.entries=g.mask := of_decide_eq_true pm
  let k := n/278460
  let u := k%g.m
  let v := k/g.m
  have bit : (rowMask g.entries).testBit u=true := by rw [mask_ok]; exact hit
  obtain ⟨w,mem⟩ := row_of_mask bit
  have wc : closes g.m u w=true := List.all_eq_true.mp all (u,w) mem
"""+text[j:]
pattern=re.compile(r'(private def group([0-9]+) : Group := ⟨([0-9]+),(0x[0-9a-f]+),)\[([^\n]+?)\]⟩')
seen=set();stats={"conductors":0,"rangeTestsBefore":0,"witnessTestsBefore":0,"witnessTestsAfter":0}
def transform(matches):
    prefix,qs,ms,mask,old=matches.groups();q=int(qs);assert q==int(ms) and q not in seen
    seen.add(q);rows=groups[q];ws=[tuple(map(int,t)) for t in re.findall(r"⟨([0-9]+),([0-9]+),([0-9]+)⟩",old)]
    assert int(mask,16)==sum(1<<r for r in {u for u,_ in rows})
    def closes(u,w):
        a,b,c=w;m=5*a*b*c-1
        return min(w)>0 and m>108 and 108*5*b*b*c<=(m-108)*2241206 and (a*(278460*u+1)+b)%m==0 and (a*278460*q)%m==0
    out_rows=[]
    for u,(m,a,b,c) in sorted(rows):
        assert 0<=u<q and (a,b,c) in ws and m==5*a*b*c-1 and closes(u,(a,b,c))
        stats["witnessTestsBefore"]+=next(i for i,w in enumerate(ws,1) if closes(u,w))
        out_rows.append(f"({u},⟨{a},{b},{c}⟩)")
    stats["rangeTestsBefore"]+=q;stats["witnessTestsAfter"]+=len(rows);stats["conductors"]+=1
    return prefix+"["+(",".join(out_rows))+"]⟩"
text=pattern.sub(transform,text);assert seen==set(groups) and stats["witnessTestsAfter"]==1886
out.write_text(text);b=out.read_bytes();assert len(b)<=524288
print(json.dumps(dict(stats,source=object_id(source_bytes),output=object_id(b),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())))
