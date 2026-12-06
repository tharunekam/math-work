"""Emit the global 42-point bound from the original classification and geometry modules."""
import json
import os
from pathlib import Path

ROUTE = "FourTermInterval.CatalogueRouting"
CENSUS = "FourTermInterval.Population22Partition"
GEOMETRY = "Erdos142Interval90.AdjacentHalves"
SPACE = "Erdos142Interval90.DenseHalves.Global42"


def fold(labels, join):
    if len(labels) == 1:
        return labels[0]
    mid = len(labels)//2
    return f"({join} {fold(labels[:mid],join)} {fold(labels[mid:],join)})"


def compose(stock, build, version, plan, provenance):
    def emit(name, deps, body):
        header = ["import "+mod for mod in deps]+["", "namespace "+SPACE,
            "open FourTermInterval FourTermInterval.Extrema", "open "+ROUTE,
            "set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
        (build/(name+".lean")).write_text("\n".join(header+body+["end "+SPACE,""]),
                                         encoding="utf-8",newline="\n")
        stock.kernel(build,name)

    common = "Thinning42Composition"
    emit(common,["CatalogueRouteBank","Population22Partition","ThinDenseHalf"],[
        "def Geometric (xs : List Nat) : Prop := ∀ w ∈ xs, ∀ s : Nat → Bool,",
        "  Free s 90 → mask s 0 45 = w → count s 0 90 ≤ 40",
        "theorem append_geo {xs ys : List Nat} (left : Geometric xs) (right : Geometric ys) :",
        "    Geometric (xs ++ ys) := by",
        "  intro w member", "  rcases List.mem_append.mp member with before | after",
        "  · exact left w before", "  · exact right w after",
        "abbrev Within (lo hi : Nat) := "+CENSUS+".Cover lo hi bank.words",
        "theorem extend {lo mid hi : Nat} (a : Within lo mid) (b : Within mid hi) : Within lo hi := by",
        "  intro s free dens lower upper",
        "  by_cases side : mask s 0 10 < mid",
        "  · exact a s free dens lower side", "  · exact b s free dens (by omega) upper"])

    geom_modules = []
    for i in range(24):
        original = f"Full22Part{i:02}Catalogue"
        module = f"Thinning42Numeric{i:02}"
        geom_modules.append(module)
        emit(module,[common,original],[
            f"theorem numeric{i:02} : Geometric Numeric{i:02}.index.words := by",
            "  intro w member s free actual",
            f"  apply {GEOMETRY}.{original}.upper free", "  rw [actual]",
            f"  change w ∈ Numeric{i:02}.original at member",
            f"  have same : Numeric{i:02}.original = {GEOMETRY}.{original}.catalogue := rfl",
            "  exact same ▸ member"])

    geo_bank = "Thinning42Geometric"
    emit(geo_bank,geom_modules,[
        "theorem all_geometric : Geometric bank.words :=",
        "  "+fold([f"numeric{i:02}" for i in range(24)],"append_geo")])

    fibres = []
    for i,(lo,hi) in enumerate(plan["ranges"]):
        orig = f"Pop22Range{i:02}"
        module = f"Thinning42Fibre{i:02}"
        fibres.append(module)
        lines = []
        for key in range(lo,hi):
            old = CENSUS+f".Pop22Key{key:04}.result.words"
            lines += [f"private theorem initial{key:04} : Included bank {old} :=",
                      f"  Initial{key:04}.included"]
        lines += [f"private theorem fibre{i:02} : Included bank {CENSUS}.{orig}.result.words :=",
                  "  "+fold([f"initial{k:04}" for k in range(lo,hi)],ROUTE+".append"),
                  f"theorem within{i:02} : Within {lo} {hi} := by",
                  "  intro s free size lower upper",
                  f"  exact fibre{i:02} _ ({CENSUS}.{orig}.result.cover s free size lower upper)"]
        emit(module,[common,f"CatalogueRouteInitial{i:02}",orig],lines)

    name = "Erdos142Upper42"
    emit(name,[geo_bank,*fibres],[
        "theorem classified : Within 0 1024 :=",
        "  "+fold([f"within{i:02}" for i in range(len(fibres))],"extend"),
        "theorem exact_twenty_two (s : Nat → Bool) (free : Free s 90) (size : count s 0 45 = 22) :",
        "    count s 0 90 ≤ 40 := by",
        "  have localFree : Free s 45 := by",
        "    intro a d pos last h0 h1 h2 h3",
        "    exact free a d pos (by omega) h0 h1 h2 h3",
        f"  have listed := {CENSUS}.complete classified s localFree size",
        "  exact all_geometric _ listed s free rfl",
        "theorem upper42 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 42 :=",
        "  Erdos142Interval90.DenseHalves.upper42_of_thinning exact_twenty_two free"])
    names = [(name,SPACE+"."+k) for k in ("classified","exact_twenty_two","upper42")]
    names += [(geo_bank,SPACE+".all_geometric"),("ThinDenseHalf","Erdos142Interval90.DenseHalves.thin_left")]
    audited = stock.audit(build,"AuditErdos142Upper42",names)
    result=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
                populations=[22],width=90,upper_bound=42,geometric_ranges=24,
                physical_profiles=265779,initial_patterns=1024,origins=provenance,axioms=audited,exit_status=0)
    (build/"thinning-upper42.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)
