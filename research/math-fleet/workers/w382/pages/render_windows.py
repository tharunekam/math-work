"""Split a resolution table and its checks along actual clause boundaries."""
from pathlib import Path
from hashlib import sha256


def render(out, table, n, k):
    table.extend([
        "def original (i : Nat) : Bool := table i == fromFormula formula i",
        "def derived (i : Nat) : Bool := checkedAt table parents i",
        "end Erdos142Interval90.CataloguePrefix", ""
    ])
    (out/"CataloguePrefixData.lean").write_text("\n".join(table))
    namespace="namespace Erdos142Interval90.CataloguePrefix"
    opening="open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.Resolution"
    close="end Erdos142Interval90.CataloguePrefix"
    modules=["CataloguePrefixInput","CataloguePrefixData"]
    groups={}
    for label,pred,start,stop,chunk in [("Source","original",0,n,24),("Step","derived",n,n+k,6)]:
        bounds=[]
        for j,a in enumerate(range(start,stop,chunk)):
            b=min(stop,a+chunk)
            name=f"CataloguePrefix{label}{j:02d}"
            declaration=f"{pred}{j:02d}"
            body=["import CataloguePrefixData","",namespace,opening,
                  "set_option maxHeartbeats 0","set_option maxRecDepth 32768","",
                  f"theorem {declaration} : Window {pred} {a} {b} :=",
                  f"  window_of_all {pred} {a} {b-a} (by decide +kernel)",
                  "",f"#print axioms {declaration}",close,""]
            (out/(name+".lean")).write_text("\n".join(body))
            modules.append(name)
            bounds.append(declaration)
        groups[pred]=bounds
    def chain(xs):
        if len(xs)==1:return xs[0]
        m=len(xs)//2
        return f"(join_windows {chain(xs[:m])} {chain(xs[m:])})"
    body=["import "+name for name in modules[2:]]+["",namespace,opening,"set_option maxRecDepth 65536","","",
          f"theorem verified_source : Window original 0 {n} := {chain(groups['original'])}",
          f"theorem verified_steps : Window derived {n} {n+k} := {chain(groups['derived'])}", "",
          "theorem all_rows {s : Nat → Bool} (free : Free s 45) (enough : 23 ≤ count s 0 45) :",
          f"    ∀ i < {n+k}, Sat (fun j => atomValue s (tags j)) (table i) := by",
          f"  apply append_checked (first := {n}) (parents := parents) _ verified_steps",
          f"  exact original_window (n := {n}) table (satisfied free enough)",
          "    (by rw [input_count]; exact Nat.le_refl _) verified_source", "",
          "#print axioms all_rows",close,""]
    (out/"CataloguePrefixPage.lean").write_text("\n".join(body))
    modules.append("CataloguePrefixPage")
    return {name: sha256((out/(name+".lean")).read_bytes()).hexdigest() for name in modules}
