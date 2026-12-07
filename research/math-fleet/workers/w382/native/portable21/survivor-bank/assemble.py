"""Join sorted numerical ordinals to the concrete physical certificates."""
import base64
from hashlib import sha256
import json
from pathlib import Path

NS="Erdos142Interval90.WholeRight"
def write_module(build,name,imports,body):
    lines=[*("import "+m for m in imports),"","namespace "+NS,"set_option maxHeartbeats 0",
           "set_option maxRecDepth 131072",*body,"end "+NS,""]
    (build/(name+".lean")).write_text("\n".join(lines),encoding="utf8",newline="\n")


def original_words(supplier):
    data=base64.b64decode(supplier.read_bytes().strip(),validate=True)
    assert len(data)==115400 and sha256(data).hexdigest()=="68740a7ef29147f93a467caa613a878ec74b00d7d058a89bc7b97f03b303a481"
    words=[]
    previous=gap=0
    scale=1
    for b in data:
        gap+=(b&127)*scale
        if b&128:
            scale*=128
        else:
            assert gap>0
            previous+=gap
            words.append(previous)
            gap,scale=0,1
    assert scale==1 and len(words)==33840 and previous==32677591819189
    return words


def range_join(build,root,first,words,terminal,eleven):
    tag=f"{first:05}"
    folder=root/"survivors"/tag
    meta=json.loads((folder/"manifest.json").read_bytes())
    fresh=json.loads((folder/"index.json").read_bytes())["lefts"]
    prev=meta["origin"]["previouslyCovered"]
    stop=min(first+1024,33840)
    assert meta["origin"]["first"]==first and meta["origin"]["stop"]==stop
    assert sorted(fresh+[w for w,_ in prev])==words[first:stop]
    cols=[f"private def reuse{tag} : List Nat := ["+",".join(str(w) for w,_ in prev)+"]"]
    proof="empty_bank"
    for w,c in reversed(prev):
        if w==c and c in terminal:
            use=f"(wholeRightCases_safe {c} (by decide +kernel))"
        else:
            assert c in eleven and w&c==c
            use=f"(safe_of_subset (elevenSiteCases_safe {c} (by decide +kernel)) (left := {w}) (by decide))"
        proof=f"(cons_bank {use} {proof})"
    cols.append(f"private theorem reuseSafe{tag} : Bank reuse{tag} := {proof}")
    generated=f"survivor{tag}Cases"
    fresh_set=set(fresh)
    flags=sum(1<<i for i,w in enumerate(words[first:stop]) if w in fresh_set)
    cols += [f"theorem sortedBank{tag} : Bank chunk{tag}.toList := by",
             f"  have e : chunk{tag}.toList = weave {stop-first} {flags} {generated} reuse{tag} := by decide +kernel",
             f"  rw [e]",
             f"  exact weave_safe _ _ {generated}_safe reuseSafe{tag}"]
    module="SortedBank"+tag
    write_module(build,module,["BankIndex","SurvivorWords"+tag,"Survivor"+tag+"Results",
                               "WholeRightResults","ElevenSiteResults"],cols)
    return module


def joins(build,root,words):
    terminal=set(json.loads((root/"terminal/index.json").read_bytes())["lefts"])
    eleven=set(json.loads((root/"eleven/index.json").read_bytes())["lefts"])
    mods=[]
    for first in range(0,33840,1024):
        mods.append(range_join(build,root,first,words,terminal,eleven))
    acc="True.intro"
    for first in reversed(range(0,33840,1024)):
        acc=f"⟨sortedBank{first:05},{acc}⟩"
    body=[f"private theorem chunk_banks : BlocksBank survivorChunks := {acc}",
          "theorem all_survivors_safe : Bank survivorWords := blocks_sound chunk_banks",
          "theorem safe_of_indexed_survivor {w : Nat} (h : survivorMember w = true) : Safe w :=",
          "  all_survivors_safe w (survivorMember_mem h)",
          "#print axioms all_survivors_safe","#print axioms safe_of_indexed_survivor"]
    write_module(build,"SurvivorBankComplete",["SurvivorIndex",*mods],body)
    return mods+["SurvivorBankComplete"]
