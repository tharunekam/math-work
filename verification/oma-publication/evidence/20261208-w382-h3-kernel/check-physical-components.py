"""Check the four independent Erdős 142 components with the original Lean release."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
REPOSITORY = Path(subprocess.check_output(["git", "-C", str(BASE), "rev-parse", "--show-toplevel"], text=True).strip())
RELEASE = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FILES = {
    "packed-visit/DirectionalAvailability.lean": "OMA.Erdos142P22.",
    "rank22-cores/rational-cover/WeightedCover.lean": "",
    "rank22-cores/rational-cover/WholeBoardInequalities.lean": "",
    "rank22-cores/rational-cover/hereditary/SixteenSiteFractionalBound.lean": "",
}


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPOSITORY), *args], text=True).strip()


def check(compiler, version, pinned, source, prefix, output):
    directory = output / source.stem
    directory.mkdir(parents=True, exist_ok=True)
    contents = source.read_bytes()
    repository_path = source.relative_to(REPOSITORY).as_posix()
    expected_blob = git("rev-parse", pinned + ":" + repository_path)
    actual_blob = git("hash-object", "--no-filters", str(source))
    if actual_blob != expected_blob:
        raise ValueError("source bytes differ from the committed Git blob")
    raw = contents.decode("utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", raw):
        raise ValueError("unexpected proof token")
    names = [prefix + name for name in re.findall(r"^#print axioms (\S+)$", raw, re.M)]
    if not names:
        raise ValueError("no declared axiom inspections")
    if source.name == "DirectionalAvailability.lean":
        fragment = (source.parent / "DirectionalAvailability.leanfrag").read_bytes()
        if fragment not in contents:
            raise ValueError("published integration fragment differs from kernel source")
    shutil.copyfile(source, directory / source.name)
    args = [str(compiler), "-o", source.stem + ".olean", source.name]
    start = time.monotonic()
    with (directory / "compiler.log").open("wb") as logfile:
        try:
            exitcode = subprocess.run(args, cwd=directory, stdout=logfile, stderr=subprocess.STDOUT, timeout=(1500 if source.name in {"MovingWindowExamples.lean", "PairCoverStandalone.lean"} else 660)).returncode
        except subprocess.TimeoutExpired:
            exitcode = 124
    logbytes = (directory / "compiler.log").read_bytes()
    stdout = logbytes.decode("utf-8", errors="replace")
    axioms = {}
    for name in names:
        matches = re.findall("^'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", stdout, re.M)
        if len(matches) == 1:
            axioms[name] = sorted({x.strip() for x in matches[0].split(",") if x.strip()})
    passed = (exitcode == 0 and set(axioms) == set(names)
              and all(set(row) <= ALLOWED for row in axioms.values()))
    report = {"source_path": repository_path, "source_commit": pinned, "source_blob": actual_blob,
              "source_sha256": hashlib.sha256(contents).hexdigest(), "workflow_commit": os.environ["GITHUB_SHA"],
              "compiler_version": version, "command": args, "exit": exitcode,
              "seconds": round(time.monotonic() - start, 3), "axioms": axioms,
              "compiler_output_sha256": hashlib.sha256(logbytes).hexdigest(), "accepted": passed}
    (directory / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(stdout, flush=True)
    print("W382_COMPONENT " + json.dumps(report, sort_keys=True), flush=True)
    return passed


def main():
    compiler = Path(sys.argv[1]).resolve(strict=True)
    version = subprocess.check_output([str(compiler), "--version"], text=True).strip()
    if "4.33.1" not in version or RELEASE not in version:
        raise ValueError("incorrect compiler release")
    pinned = git("rev-parse", "HEAD")
    output = Path("physical-kernel-receipts").resolve()
    outcomes = []
    requested = sys.argv[2:]
    available = dict(FILES)
    available.update({
        "rank22-cores/rational-cover/hereditary/translated/TranslatedCover.lean": "",
        "rank22-cores/rational-cover/hereditary/translated/MovingWindowExamples.lean": "",
        "rank22-cores/rational-cover/affine-transfer/UnitCompletion.lean": "",
        "rank22-cores/pair-cover/PairCoverStandalone.lean": "",
        "rank22-cores/punctured-interval/PuncturedInterval.lean": "",
        "rank22-cores/punctured-interval/PuncturedExamples.lean": "",
        "rank22-cores/punctured-interval/whole-board/OmissionSoundness.lean": "",
        "rank22-cores/punctured-interval/whole-board/PhysicalOmissionExamples.lean": "",
    })
    if requested == ["--all"]:
        modules = available.items()
    elif requested:
        if len(set(requested)) != len(requested) or not set(requested) <= set(available):
            raise ValueError("unexpected component module selection")
        modules = [(src, available[src]) for src in requested]
    else:
        modules = FILES.items()
    for src, prefix in modules:
        try:
            outcomes.append(check(compiler, version, pinned, BASE / src, prefix, output))
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            print(src + ": " + str(exc), flush=True)
            outcomes.append(False)
    return 0 if all(outcomes) else 1


if __name__ == "__main__":
    sys.exit(main())
