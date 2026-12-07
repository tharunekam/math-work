"""Regenerate the two exact proof projects from the hash-bound preceding stock verifier."""
from pathlib import Path
from hashlib import sha256
import json
import sys


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def replace_checked(text, old, new):
    if old not in text:
        raise ValueError("Input template changed: " + repr(old))
    return text.replace(old, new)


def main():
    here = Path(__file__).resolve().parent
    previous = here.parent.parent / "stock-838309"
    output = Path(sys.argv[1]).resolve()
    inputs = json.loads((here / "stock-inputs.json").read_text())
    for name, expected in inputs["previous_templates"].items():
        assert digest(previous / name) == expected
    for row in inputs["cases"]:
        gap, height, cutoff = row["gap"], row["width"], row["cutoff"]
        assert height == gap - 1 and row["windows"] == 205
        vector = here.parent / f"gap-{gap}.json"
        assert digest(vector) == row["vector_sha"]
        case = output / str(gap)
        case.mkdir(parents=True, exist_ok=True)
        grading = (previous / "grade.py").read_text()
        splitting = (previous / "split.py").read_text()
        core = (previous / "PrimeCover838310.lean").read_text()
        splitting = replace_checked(splitting, "65ea4fe9dd734306f60bbe5072dfc7798ebdeeeec35af36993f8422f1a2ec848", row["generated_sha"])
        grading = replace_checked(grading, "01684856095716d1b66050b133643580b201e19bafe7b75ae5353be601d63321", row["vector_sha"])
        grading = replace_checked(grading, 'env["LEAN_PATH"] = str(staging) + os.pathsep + env.get("LEAN_PATH", "")',
            'imports = [str(Path(part).resolve()) for part in env.get("LEAN_PATH", "").split(os.pathsep) if part]\n'
            '    env["LEAN_PATH"] = os.pathsep.join([str(staging), *imports])')
        grading = replace_checked(grading, 'transcript.write_bytes(run.stdout)',
            'transcript.write_bytes(run.stdout)\n'
            '    if run.returncode:\n'
            '        print(f"{name}: stock exit {run.returncode}", flush=True)\n'
            '        print(run.stdout.decode("utf-8", errors="replace"), flush=True)')
        grading = replace_checked(grading, 'command = [lean, "-j1", "-M2400",',
            'command = [lean, "-j1", "-M5500" if name.startswith("Canonical") else "-M2400", "-s65536",')
        grading = replace_checked(grading, '        verify("Canonical838310")',
            '        shutil.copyfile(conf.source / "CanonicalSmallDivisorCover.lean", stage / "CanonicalSmallDivisorCover.lean")\n'
            '        verify("CanonicalSmallDivisorCover")\n'
            '        verify("Canonical838310")')
        for old, new in [("838310", str(gap)), ("838309", str(height)), ("128959", str(cutoff))]:
            splitting = splitting.replace(old, new)
            grading = grading.replace(old, new)
            core = core.replace(old, new)
        (case / "split.py").write_text(splitting)
        (case / "grade.py").write_text(grading)
        (case / f"PrimeCover{gap}.lean").write_text(core)
        for name in ["CanonicalSmallDivisorCover.lean", f"Canonical{gap}.lean"]:
            (case / name).write_bytes((here / name).read_bytes())


if __name__ == "__main__":
    main()
