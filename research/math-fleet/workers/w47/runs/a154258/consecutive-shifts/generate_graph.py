"""Generate the complete stock-Lean proof that every binary input reaches a classified endpoint."""
from pathlib import Path
import sys
from generate_certificate import graph

CHUNK = 8

NS = "SunA154258.ConsecutiveShifts.Graph"
DATA_GROUP = 512
PER_TABLE = 32


def header(imports):
    return ("module\nprelude\n" + "".join("public import " + name + "\n" for name in imports)
            + "@[expose] public section\nset_option maxRecDepth 20000\n"
            + "set_option maxHeartbeats 0\nnamespace " + NS + "\n"
            + "open SunA154258.ConsecutiveShifts.Machine\n")


def write(out, name, imports, body):
    (out / (name + ".lean")).write_text(header(imports) + body + "\nend " + NS + "\n")


def data_modules(out, codes, targets):
    names = []
    for lo in range(0, len(codes), DATA_GROUP):
        group = lo // DATA_GROUP
        name = f"ShiftData{group:02d}"
        names.append(name)
        definitions, chunks = [], []
        for start in range(lo, min(lo + DATA_GROUP, len(codes)), PER_TABLE):
            tag = f"table{start:04d}"
            chunks.append(tag)
            values = [f"({codes[i]}, {targets[i][0]}, {targets[i][1]})"
                      for i in range(start, min(start + PER_TABLE, len(codes)))]
            definitions.append(f"def {tag} : Array (Nat × Nat × Nat) := #[\n  "
                               + ",\n  ".join(values) + "]")
        cases = [f"  | {j} => {tag}[n%{PER_TABLE}]!" for j, tag in enumerate(chunks)]
        definitions.append(f"def data{group:02d} (n : Nat) : Nat × Nat × Nat :=\n"
                           + f"  match n/{PER_TABLE} with\n" + "\n".join(cases)
                           + "\n  | _ => (0,0,0)")
        write(out, name, ["ShiftMachine"], "\n\n".join(definitions))
    return names


def generate(out):
    out.mkdir(parents=True, exist_ok=True)
    keys, refs = graph()
    size = len(keys)
    data = data_modules(out, keys, refs)
    cases = "".join(f"  | {j} => data{j:02d} (i%{DATA_GROUP})\n" for j in range(len(data)))
    code = f"""def row (i : Nat) : Nat × Nat × Nat :=
  match i/{DATA_GROUP} with
{cases}  | _ => (0,0,0)

abbrev size : Nat := {size}
def label (i : Fin size) : Nat := (row i.val).1
def target (i : Nat) : Fin size := ⟨i % size, Nat.mod_lt _ (by decide)⟩
def edge0 (i : Fin size) : Fin size := target (row i.val).2.1
def edge1 (i : Fin size) : Fin size := target (row i.val).2.2

def tested (i : Nat) : Bool :=
  let r := row i
  checkRow r.1 (row (r.2.1 % size)).1 (row (r.2.2 % size)).1

theorem tested_of_row (i x a b u v : Nat) (h : row i = (x,a,b))
    (hu : (row (a % size)).1 = u) (hv : (row (b % size)).1 = v)
    (valid : checkRow x u v = true) : tested i = true := by
  simpa only [tested,h,hu,hv] using valid

def segment (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => segment lo n && tested (lo+n)

theorem segment_at (lo n i : Nat) (hi : lo ≤ i ∧ i < lo+n)
    (h : segment lo n = true) : tested i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨priorSegment,last⟩ := Bool.and_eq_true_iff.mp h
    exact if hlast : i = lo+n then by simpa [hlast] using last
      else ih (by omega) priorSegment

theorem concatenate (lo n m : Nat) (ha : segment lo n = true) (hb : segment (lo+n) m = true) :
    segment lo (n+m) = true := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp hb
    apply Bool.and_eq_true_iff.mpr
    exact ⟨ih prior, by simpa [Nat.add_assoc] using last⟩
"""
    write(out, "ShiftTable", data, code)
    modules = []
    for lo in range(0, size, CHUNK):
        block = lo // CHUNK
        name = f"ShiftCert{block:03d}"
        length = min(CHUNK, size - lo)
        parts = []
        joined = "(show segment " + str(lo) + " 0 = true from rfl)"
        for j in range(length):
            i = lo + j
            a, b = refs[i]
            # Evaluate the arithmetic on numeral arguments. Definitional lookup
            # of the three table rows runs once, independently of the state computation.
            parts.append(f"private theorem literal{i} : checkRow {keys[i]} {keys[a]} {keys[b]} = true := by decide +kernel")
            parts.append(f"private theorem atRow{i} : tested {i} = true := by\n"
                         + f"  apply tested_of_row {i} {keys[i]} {a} {b} {keys[a]} {keys[b]}\n"
                         + f"  · rfl\n  · rfl\n  · rfl\n  · exact literal{i}")
            joined = f"(Bool.and_eq_true_iff.mpr ⟨{joined}, atRow{i}⟩)"
        parts.append(f"theorem certified{block:03d} : segment {lo} {length} = true := {joined}\n#print axioms certified{block:03d}")
        statement = "\n\n".join(parts) 
        write(out, name, ["ShiftTable"], statement)
        modules.append((name, f"certified{block:03d}", lo, length))
    build = [*data, "ShiftTable", *(rec[0] for rec in modules)]
    level = 0
    while len(modules) > 1:
        higher = []
        for start in range(0, len(modules), 8):
            group = modules[start:start+8]
            name = f"ShiftCombine{level}_{start//8:03d}"
            base = group[0][2]
            length = group[0][3]
            proof = group[0][1]
            for _, thm, subbase, sublength in group[1:]:
                assert subbase == base + length
                proof = f"(concatenate {base} {length} {sublength} {proof} {thm})"
                length += sublength
            thm = f"combined{level}_{start//8:03d}"
            write(out, name, [r[0] for r in group],
                  f"theorem {thm} : segment {base} {length} = true := {proof}\n")
            higher.append((name, thm, base, length))
            build.append(name)
        modules = higher
        level += 1
    root, thm, lo, length = modules[0]
    assert lo == 0 and length == size
    final = f"""theorem all_binary_words (digits : List Bool) :
    endOK (walk (nodeKey 0 0 (normalized [init])) digits) = true := by
  have start : nodeKey 0 0 (normalized [init]) = label (0 : Fin size) := by decide +kernel
  rw [start]
  apply closed_walk label (fun i => label (edge0 i)) (fun i => label (edge1 i))
  · intro i
    exact segment_at 0 size i.val (by have h := i.isLt; omega) {thm}
  · intro i
    exact ⟨edge0 i, rfl⟩
  · intro i
    exact ⟨edge1 i, rfl⟩

#print axioms all_binary_words
"""
    write(out, "ShiftAllWords", [root], final)
    build.append("ShiftAllWords")
    (out / "order.txt").write_text("\n".join(["ShiftMachine", *build]) + "\n")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
