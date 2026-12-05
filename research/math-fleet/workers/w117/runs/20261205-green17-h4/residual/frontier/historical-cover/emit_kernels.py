"""Emit composable Lean kernel checks for every unit-clause certificate in the reconstructed cover."""
import argparse
import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
residual = here.parents[1]
sys.path.insert(0, str(residual / "sparse"))
from emit_sparse_case import lean_list, literal, make_rows


def group_source(group, rows, geom):
    records = []
    for row in rows:
        conclusion, hints = row["steps"][0]
        assert len(row["steps"]) == 1 and row["clause"] == conclusion
        assert all(1 <= h <= 21602 for h in hints)
        full_guard = lean_list(literal(x) for x in reversed(row["guard"]))
        premises = lean_list(literal(-x) for x in conclusion)
        origins = lean_list(geom[h-1][0] for h in hints)
        records.append(f"  ⟨{full_guard}, {premises}, {origins}⟩")
    entries = ",\n".join(records)
    return f"""import HistoricalUnitCore

namespace Green17Bridge.Historical.Part{group:02d}
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List UnitCertificate := [
{entries}]

theorem provenance : entries.all UnitCertificate.validOrigins = true := by decide +kernel
theorem replays : entries.all UnitCertificate.validReplay = true := by decide +kernel

def guards : List (List (Literal Nat)) := entries.map UnitCertificate.guard

theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=
  excluded_of_checked_group entries provenance replays

end Green17Bridge.Historical.Part{group:02d}

#print axioms Green17Bridge.Historical.Part{group:02d}.excludes
"""


def assemble(count, module_stem="HistoricalPart", group_stem="Part", guard_count=432,
             assembly_namespace="Green17Bridge.Historical"):
    imports = "\n".join(f"import {module_stem}{i:02d}" for i in range(count))
    parts = [f"{group_stem}{i:02d}" for i in range(count)]
    expression = parts[-1] + ".guards"
    for part in reversed(parts[:-1]):
        expression = f"{part}.guards ++ ({expression})"
    cases = " | ".join("h" for _ in parts)
    applications = "\n".join(f"  · exact {part}.excludes cube h" for part in parts)
    return f"""{imports}
import HistoricalCover

namespace {assembly_namespace}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def certifiedGuards : List (List (Literal Nat)) :=
  {expression}

theorem certified_count : certifiedGuards.length = {guard_count} := by decide +kernel

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) :
    ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with {cases}
{applications}

/-- It suffices to exclude the other original terminal guards in the exhaustive historical tree. -/
theorem unsat_of_remaining
    (remaining : ∀ cube ∈ historicalTree.guards [], cube ∉ certifiedGuards →
      ExcludesCube counterexampleCNF cube) : counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · exact remaining cube htree h f hs hm

end {assembly_namespace}

#print axioms {assembly_namespace}.certified_count
#print axioms {assembly_namespace}.certified_excludes
#print axioms {assembly_namespace}.unsat_of_remaining
"""


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    data = json.loads((here / "original-clause-exclusions.json").read_text())
    assert len(data) == 432
    geom = make_rows()
    original = (residual / "inputs" / "formula.cnf").read_text().splitlines()[1:]
    assert [row for _, row in geom] == [list(map(int, x.split()[:-1])) for x in original]
    size = 24
    for i in range(0, len(data), size):
        group = i // size
        (out / f"HistoricalPart{group:02d}.lean").write_text(group_source(group, data[i:i+size], geom))
    (out / "HistoricalRemaining.lean").write_text(assemble(len(data) // size))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    main(parser.parse_args().out)
