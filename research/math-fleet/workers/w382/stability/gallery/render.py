"""Translate all 5,500 physical obstructions from zero-based data into one-based Lean."""
import json
from pathlib import Path
import sys


def render(directory):
    records = json.loads(Path(__file__).with_name("anchors.json").read_bytes())
    assert len(records) == 110
    directory.mkdir(parents=True, exist_ok=True)
    groups = []
    names = []
    for start in range(0, len(records), 5):
        group = f"PositiveGroup{start//5:02}"
        groups.append(group)
        text = ["import PositiveFamilies", "", "namespace Erdos142Interval90.PositiveFamilies",
                "set_option maxRecDepth 65536", "set_option maxHeartbeats 0", ""]
        ids = []
        for j, record in enumerate(records[start:start+5], start):
            name = f"family{j:03}"
            ids.append(name)
            names.append(name)
            mask = int(record["centre"])
            support = [i+1 for i in range(90) if (mask >> i) & 1]
            anchor = [i+1 for i in record["anchor"]]
            assert len(support) == 40 and 23 <= len(anchor) <= 26
            bank = ["⟨0,0⟩"]*90
            for x,a,b,c,d in record["obstructions"]:
                assert b-a == c-b == d-c > 0 and x in (a,b,c,d)
                assert all(i==x or i+1 in anchor for i in (a,b,c,d))
                bank[x] = f"⟨{a+1},{b-a}⟩"
            text += [f"def {name} : Family := ⟨{anchor}, {support}, #[{','.join(bank)}]⟩", ""]
        text += [f"def {group} : List Family := [{','.join(ids)}]",
                 f"theorem {group}_checked : {group}.all Family.checked = true := by decide +kernel",
                 "", "end Erdos142Interval90.PositiveFamilies", ""]
        (directory / (group + ".lean")).write_text("\n".join(text))
    top = ["import "+g for g in groups]
    top += ["", "namespace Erdos142Interval90.PositiveFamilies",
            "def gallery : List Family := " + " ++ ".join(groups),
            "theorem gallery_checked : gallery.all Family.checked = true := by",
            "  simp only [gallery, List.all_append, "+", ".join(g+"_checked" for g in groups)+"]",
            "", "theorem gallery_upper {f : Family} (inside : f ∈ gallery) {T : Finset Nat}",
            "    (bounds : T ⊆ Finset.Icc 1 90) (free : (T : Set Nat).IsAPOfLengthFree 4)",
            "    (retains : ∀ x ∈ f.anchor, x ∈ T) : T.card ≤ 40 :=",
            "  family_in_group gallery_checked inside bounds (noFour_of_canonical free) retains",
            "", "end Erdos142Interval90.PositiveFamilies", ""]
    (directory / "PositiveGallery.lean").write_text("\n".join(top))
    return groups


if __name__ == "__main__":
    render(Path(sys.argv[1]))
