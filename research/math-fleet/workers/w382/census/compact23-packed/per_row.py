"""Split the original predicate by row without changing any Entry, code or partition."""
import re

NAMESPACE = "Erdos142Interval90.PhysicalDecision.Numeric.Full"
ROW = re.compile(r"⟨(\d+), 17, (0x[0-9a-f]+)⟩")

def save(build, name, source):
    (build / (name + ".lean")).write_text(source, encoding="utf-8", newline="\n")

def base(build):
    save(build, "NumericPhysicalCons", """import NumericPhysicalDecision

namespace Erdos142Interval90.PhysicalDecision.Numeric.Full

theorem all_cons_of_checked {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (head : p x = true) (tail : xs.all p = true) : (x::xs).all p = true := by
  simp only [List.all_cons,head,tail,Bool.and_self]

theorem fork_checked {known absent site upper : Nat} {no yes : Certificate}
    (inside : site < 90)
    (left : no.check Small.intervalCaps upper known (absent ||| 2^site) = true)
    (right : yes.check Small.intervalCaps upper (known ||| 2^site) absent = true) :
    (Certificate.split site no yes).check Small.intervalCaps upper known absent = true := by
  simp only [Certificate.check,inside,decide_true,left,right,Bool.and_self]

end Erdos142Interval90.PhysicalDecision.Numeric.Full
""")

def checked_row(name, word, code, widths):
    goal = [f"theorem {name} :",
            f"    (⟨{word}, 17, {code}⟩ : Entry).check partitions leafBits = true := by"]
    if len(code) <= 514:
        return goal + ["  decide +kernel",""]
    # Keep long physical trees under the same 4 GiB ceiling by composing small subtrees.
    remaining = int(code,16)
    def read(depth):
        nonlocal remaining
        assert depth <= 64 and remaining > 0
        if remaining & 1:
            site = 45 + ((remaining >> 1) & 63)
            assert site < 90
            remaining >>= 7
            left, right = read(depth+1), read(depth+1)
            return (1+left[0]+right[0],site,left,right)
        index = (remaining >> 1) & 2047
        remaining >>= 12
        return (1,widths[index])
    tree = read(0)
    assert remaining == 1
    def term(t):
        if t[0] == 1:
            return "(.leaf "+str(t[1])+")"
        return "(.split "+str(t[1])+" "+term(t[2])+" "+term(t[3])+")"
    lines, serial = [], 0
    def emit(t, known, absent):
        nonlocal serial
        serial += 1
        stem = name+"Tree"+str(serial)
        if t[0] <= 19:
            expr, ok = term(t), "by decide +kernel"
        else:
            site=t[1]
            left=emit(t[2],known,absent|(1<<site))
            right=emit(t[3],known|(1<<site),absent)
            expr=f".split {site} {left} {right}"
            ok=f"fork_checked (site := {site}) (by decide) {left}Ok {right}Ok"
        lines.extend([f"private def {stem} : Certificate := {expr}",
                      f"private theorem {stem}Ok : {stem}.check Small.intervalCaps 17 {known} {absent} = true := {ok}",""])
        return stem
    root=emit(tree,int(word),0)
    return lines+goal+[f"  change (unpack partitions leafBits {code}).check Small.intervalCaps 17 {word} 0 = true",
        f"  have decoded : unpack partitions leafBits {code} = {root} := by rfl",
        f"  exact (congrArg (fun t : Certificate => t.check Small.intervalCaps 17 {word} 0) decoded).trans {root}Ok",""]

def regroup(build, index, original, programs, widths):
    tag = f"{index:02}"
    text = (build / ("NumericPhysicalData" + tag + ".lean")).read_text(encoding="utf-8")
    entries = ROW.findall(text)
    assert len(entries) == (12 if index == 60 else 48)
    assert len({int(w) for w, _ in entries}) == len(entries)
    imports, proofs, expected = [], [], {}
    for start in range(0, len(entries), 4):
        module = f"NumericPhysicalRows{tag}x{start:02}"
        lines = ["import NumericPhysicalData"+tag, "import NumericPhysicalCons", "", "namespace "+NAMESPACE,
                 "set_option maxHeartbeats 0", "set_option maxRecDepth 65536", ""]
        names = []
        for offset, (word, code) in enumerate(entries[start:start+4], start):
            assert programs[int(word)] == (17,int(code,16))
            name = f"checkedCase{tag}x{offset:02}"
            lines += checked_row(name,word,code,widths)
            proofs.append(name)
            names.append(name)
        lines += ["#print axioms "+name for name in names]
        lines += ["end "+NAMESPACE,""]
        save(build,module,"\n".join(lines))
        imports.append(module)
        expected[module]=[NAMESPACE+"."+n for n in names]
    # The replacement only changes the proof of checkedNN. The exact original header theorem follows.
    first, rest = original.split("theorem checked"+tag+" :",1)
    goal, tail = rest.split(":= by\n  decide +kernel",1)
    checked = "rfl"
    for name in reversed(proofs):
        checked = f"(all_cons_of_checked {name} {checked})"
    combined = ("import NumericPhysicalCons\n" + "".join("import "+m+"\n" for m in imports) +
                first + "theorem checked"+tag+" :" + goal + ":=\n  " + checked + tail)
    save(build,"NumericPhysicalPart"+tag,combined)
    return expected
