"""Compile the source files in dependency order and audit their public theorems."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODULES = {'WellFoundedColoring': ['wellFounded_pair_coloring',
                         'available_of_indexed_enumeration',
                         'available_of_enumeration'],
 'IndexedMapColoring': ['color_indexed_map',
                        'indexed_boolean_sequences_escape',
                        'boolean_coloring_of_indexed_edges'],
 'IndexedMapPresentation': ['enumerate_injected_successors',
                            'color_locally_injected_map',
                            'free_class_of_local_injections'],
 'EnumeratedMapColoring': ['color_enumerated_map'],
 'EnumeratedFreeClass': ['wellFounded_of_predicate_minimum',
                         'boolean_sequences_escape',
                         'boolean_coloring_of_countable_edges',
                         'large_free_class_of_enumerated_map'],
 'ProjectedSlots': ['independent_of_projected_slots', 'row_injective_of_slots'],
 'SingularMappingBounds': ['bound_indexed_labels',
                           'bound_countably_many_labels',
                           'previous_hit_label_unique',
                           'bound_indexed_hits_in_previous_rows',
                           'bound_hits_in_previous_rows'],
 'SingularMappingDiagonal': ['separate_indexed_previous_rows',
                             'separate_previous_rows',
                             'diagonal_indexed_free_rows',
                             'diagonal_free_rows'],
 'SingularMappingTransport': ['restrictEntry_eq_some_iff',
                              'free_union_of_indexed_rows',
                              'free_union_of_disjoint_rows']}
VERSION = "4.33.1"
REVISION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--source", type=Path, default=Path(__file__).parent)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    source = args.source.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    executable = shutil.which(args.lean)
    if not executable:
        raise SystemExit(f"Lean executable unavailable: {args.lean}")
    version = subprocess.check_output([executable, "--version"], text=True).strip()
    if f"version {VERSION}," not in version or f"commit {REVISION}," not in version:
        raise SystemExit(f"Unexpected compiler: {version}")
    records = []
    with tempfile.TemporaryDirectory() as temporary:
        stage = Path(temporary)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(stage), env.get("LEAN_PATH", "")]))
        for module, theorems in MODULES.items():
            filename = module + ".lean"
            data = (source / filename).read_bytes()
            (stage / filename).write_bytes(data)
            command = [executable, "-j1", "--memory=450", "-DwarningAsError=true",
                       "-o", module + ".olean", filename]
            process = subprocess.run(command, cwd=stage, env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
            raw = process.stdout
            (output / (module + ".log")).write_bytes(raw)
            transcript = raw.decode()
            print(transcript, end="", flush=True)
            audits = {}
            for name in theorems:
                name = "OrdinalRay." + name
                quoted = re.escape("'" + name + "'")
                found = re.search(quoted + r" depends on axioms:\s*\[([^\]]*)\]", transcript)
                if found:
                    axioms = [item.strip() for item in found[1].split(",") if item.strip()]
                elif re.search(quoted + r" does not depend on any axioms", transcript):
                    axioms = []
                else:
                    raise SystemExit(f"Missing axiom audit for {name}")
                if set(axioms) - ALLOWED:
                    raise SystemExit(f"Unapproved axiom in {name}: {axioms}")
                audits[name] = axioms
            if process.returncode or re.search(r":\d+:\d+: (?:warning|error):", transcript):
                raise SystemExit(f"{module} failed the strict build")
            records.append(dict(module=module, command=command, exit=process.returncode,
                                source_sha256=hashlib.sha256(data).hexdigest(),
                                stdout_sha256=hashlib.sha256(raw).hexdigest(), audits=audits))
    receipt = dict(lean=version, compiler_commit=REVISION, source_commit=os.environ.get("GITHUB_SHA"),
                   modules=records, audited_declarations=sum(len(r["audits"]) for r in records))
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{len(records)} modules and {receipt['audited_declarations']} declarations passed.")


if __name__ == "__main__":
    main()
