"""Check the conditional coloring theorem, exact H1 type, mask bridge, and four CNF exports."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RUN = HERE.parent.parent
FORMAL_BLOB = "bbf68921225f11cb14b6ef57171b2ef4841fdd2f"
FORMAL_SOURCE = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean"


def module_body(path):
    return "\n".join(line for line in path.read_text().splitlines() if not line.startswith("import ")) + "\n"


def verify():
    checker_version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in checker_version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in checker_version
    canonical = (RUN / "checker" / "inputs" / "reductions" / FORMAL_SOURCE).read_bytes()
    identity = sha1(f"blob {len(canonical)}\0".encode() + canonical).hexdigest()
    assert identity == FORMAL_BLOB
    text = canonical.decode()
    start = text.index("def H1 : Prop :=")
    declaration = text[start:text.index("\n/-- Exactly one", start)]
    modules = [HERE / (module + ".lean") for module in
               ("CanonicalCNF", "Colors", "Atoms", "Rules", "FinalBridge")]
    modules += [HERE.parent / "dpll" / "MaskPropagation.lean", HERE / "CNFMaskBridge.lean"]
    src = "import Std.Sat.CNF\n" + "".join(module_body(path) for path in modules)
    src += "\nnamespace W40ExactStatement\n" + declaration + """
theorem target_of_cases_unsat
    (closed : ∀ first second v, ¬ Std.Sat.CNF.Sat v (W40Cases.caseCNF first second)) : H1 :=
  W40Cases.outcome_of_cases_unsat closed
end W40ExactStatement
#print axioms W40ExactStatement.target_of_cases_unsat
"""
    child = RUN / "checker" / "new-canonical" / "reductions" / FORMAL_SOURCE.replace(".lean", ".H1.R1.lean")
    child_raw = child.read_bytes()
    child_hash = sha1(f"blob {len(child_raw)}\0".encode() + child_raw).hexdigest()
    assert child_hash == "0a1eb95c8345bb88db74ed2af57fcae7a948bf49"
    child_src = child_raw.decode()
    child_ns = next(line for line in child_src.splitlines() if line.startswith("namespace "))
    decls = child_src[child_src.index("def H1 : Prop :="):child_src.index("theorem main :")]
    src += child_ns + "\n" + decls + "\nend " + child_ns.split()[1] + "\n"
    src += (HERE / "CanonicalCaseLemmas.lean.inc").read_text()
    emit = (HERE / "ExportDIMACS.lean.inc").read_text().replace("def main ", "def emitCase ")
    src += emit + "\ndef main : IO Unit := do\n"
    for i, pair in enumerate(("11", "10", "01", "00"), 1):
        src += f'  emitCase ["h{i}.cnf", "{pair[0]}", "{pair[1]}"]\n'
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        file = directory / "SemanticAudit.lean"
        file.write_text(src)
        command = ["lean", "-j1", "--run", file.name]
        proc = subprocess.run(command, cwd=tmp, capture_output=True, text=True)
        print(proc.stdout, end="")
        print(proc.stderr, end="")
        proc.check_returncode()
        cases = {}
        for i in range(1, 5):
            name = f"h{i}.cnf"
            output = (directory / name).read_bytes()
            assert output == (RUN / "sat" / "canonical-cases" / name).read_bytes(), name
            cases[name] = sha256(output).hexdigest()
    print(json.dumps({"formal_source_blob": identity, "case_source_blob": child_hash, "lean": checker_version,
                      "command": command, "exit_status": proc.returncode,
                      "audit_source_sha256": sha256(src.encode()).hexdigest(),
                      "byte_identical_outputs": cases, "official_target_checked": False}, indent=2))


if __name__ == "__main__":
    verify()
