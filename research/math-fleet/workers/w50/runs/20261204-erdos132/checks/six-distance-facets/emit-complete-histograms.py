"""Emit official Lean checks of the entire 12/13-point lower histogram input."""
import argparse
import hashlib
import re
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument("catalogue",type=Path)
parser.add_argument("out",type=Path)
args=parser.parse_args()
data=args.catalogue.read_bytes()
git=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
assert git in {"0ebf81fe81473584796150be9278f15630571faf"}
out=args.out
out.mkdir(exist_ok=True,parents=True)
namespace="Erdos132.SixColourFacets.Packed"
def save(name,lines):
    (out/(name+".lean")).write_text("\n".join(lines)+"\n")
save("FacetHistogramCore",["import PackedColourMeaning","",
    "namespace "+namespace,
    "def sixHistogram (n word : Nat) : List Nat :=",
    "  [0,1,2,3,4,5].map fun c => countColour c (n*(n-1)/2) word",
    "private def insertCount (a : Nat) : List Nat → List Nat",
    "  | [] => [a]",
    "  | b::xs => if a ≤ b then a::b::xs else b::insertCount a xs",
    "private def sortCounts : List Nat → List Nat",
    "  | [] => []",
    "  | a::xs => insertCount a (sortCounts xs)",
    "private theorem insertCount_perm (a : Nat) (xs : List Nat) : (insertCount a xs).Perm (a::xs) := by",
    "  induction xs with",
    "  | nil => exact .refl _",
    "  | cons b xs ih =>",
    "    by_cases h : a ≤ b",
    "    · simp only [insertCount,h,if_true]; exact .refl _",
    "    · simp only [insertCount,h,if_false]; exact (ih.cons b).trans (.swap a b xs)",
    "private theorem sortCounts_perm (xs : List Nat) : (sortCounts xs).Perm xs := by",
    "  induction xs with",
    "  | nil => exact .nil",
    "  | cons a xs ih => exact (insertCount_perm a _).trans (ih.cons a)",
    "def sortedHistogram (n word : Nat) : List Nat := sortCounts (sixHistogram n word)",
    "theorem sortedHistogram_perm (n w : Nat) : (sortedHistogram n w).Perm (sixHistogram n w) :=",
    "  sortCounts_perm _",
    "theorem sixHistogram_encoded (n : Nat) (es : List Nat) (len : es.length=n*(n-1)/2)",
    "    (bounded : ∀ c ∈ es, c < 8) :",
    "    sixHistogram n (encode es) = [0,1,2,3,4,5].map (fun c => es.count c) := by",
    "  simp only [sixHistogram,←len,countColour_eq_list_count,decode_encode es bounded]",
    "end "+namespace,"#print axioms "+namespace+".sixHistogram_encoded"])
mods=[];both=[]
for n,amount in [(12,15),(13,3)]:
    words=re.search(rf"def words{n} : List Nat := \[([^\]]+)\]",data.decode()).group(1).split(", ")
    assert len(words)==amount
    names=[]; histograms=[]
    for index,w in enumerate(words):
        assert re.fullmatch(r"0x[0-9a-f]+",w)
        value=int(w,16);counts=[0]*6
        for _ in range(n*(n-1)//2):
            counts[value%8]+=1
            value//=8
        assert value==0
        row=sorted(counts);histograms.append(row)
        h=f"sorted_{n}_{index}";names.append(h)
        name=f"FacetSpectrum{n}Row{index:02}";mods.append(name)
        save(name,["import FacetHistogramCore","", "namespace "+namespace,
             "set_option maxRecDepth 30000","set_option maxHeartbeats 0",
             f"theorem {h} : sortedHistogram {n} {w} = {row} := rfl",
             "end "+namespace,"#print axioms "+namespace+"."+h])
    both.append((n,names,histograms))
lines=["import PackedColourCatalogue","import DeletionAverages"]+["import "+m for m in mods]+["","namespace "+namespace,
     "set_option maxRecDepth 30000","set_option maxHeartbeats 0"]
for n,names,rows in both:
    lines += [f"theorem complete_spectra{n} : words{n}.map (sortedHistogram {n}) = {rows} := by",
              f"  simp only [words{n},List.map_cons,List.map_nil,"+",".join(names)+"]",
              f"theorem listed_histogram{n} (w : Nat) (hw : w ∈ words{n}) :",
              f"    ∃ row ∈ Erdos132.SixColourFacets.spectra{n}, row.Perm (sixHistogram {n} w) := by",
              f"  have present := List.mem_map_of_mem (f := sortedHistogram {n}) hw",
              f"  rw [complete_spectra{n}] at present",
              f"  have all : ({rows} : List (List Nat)).all (fun row => decide (row ∈ Erdos132.SixColourFacets.spectra{n})) = true := by decide",
              f"  exact ⟨_, of_decide_eq_true (List.all_eq_true.mp all _ present), sortedHistogram_perm {n} w⟩",
              f"theorem realized_spectrum{n} (row : List Nat) (hr : row ∈ Erdos132.SixColourFacets.spectra{n}) :",
              f"    ∃ w ∈ words{n}, sortedHistogram {n} w = row := by",
              f"  have all : Erdos132.SixColourFacets.spectra{n}.all (fun r => decide (r ∈ ({rows} : List (List Nat)))) = true := by decide",
              f"  have present := of_decide_eq_true (List.all_eq_true.mp all _ hr)",
              f"  rw [← complete_spectra{n}] at present",
              "  exact List.mem_map.mp present"]
lines+=["end "+namespace]+["#print axioms "+namespace+"."+s+str(n) for n,_,_ in both for s in ["listed_histogram","realized_spectrum"]]
save("FacetHistogramCatalogue",lines)
