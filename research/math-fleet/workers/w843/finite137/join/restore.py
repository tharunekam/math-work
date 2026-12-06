"""Join the four cutoff-137 native proof archives with the remaining canonical modules."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

PHASES = {
    "00": (47635771811, 146084932169),
    "01": (47635771811, 146084932096),
    "02": (47635810144, 146087013424),
    "03": (47637836508, 146090277304),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def sha(data):
    return sha256(data).hexdigest()


def gh(path):
    return subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + path])


def main():
    generated, contract_path, enrolled, objects, out, checker = (Path(p).resolve() for p in sys.argv[1:])
    modules = (generated / "modules.txt").read_text(encoding="utf-8").splitlines()
    contract = read(contract_path)
    entries = read(enrolled)
    if set(entries) != set(PHASES) or len(modules) != len(set(modules)) or modules[-1] != "Exact137":
        raise ValueError("incomplete phase or source list")
    if sum(map(len, contract.values())) != 34 or contract["Exact137"][-1] != "Fleet687.Exact137.exact_on_interval":
        raise ValueError("incomplete canonical contract")
    checker_hash = checker.read_bytes()
    if sha1(b"blob " + str(len(checker_hash)).encode() + b"\0" + checker_hash).hexdigest() != "9ff4ccb1d7adefbf26d46928973dde8ca140b359":
        raise ValueError("original kernel checker differs")
    objects.mkdir(parents=True)
    out.mkdir(parents=True)
    lean = shutil.which("lean")
    if not lean:
        raise ValueError("native Lean executable missing")
    compiler_hash = sha(Path(lean).read_bytes())
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if "4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("join requires the exact original Windows kernel")
    recovered = {}
    manifests = {}
    source_hashes = {name: sha((generated / (name + ".lean")).read_bytes()) for name in modules}
    for label, (run, job) in PHASES.items():
        packet = entries[label]
        if (packet["run"], packet["job"]) != (run, job):
            raise ValueError("unexpected original phase assignment")
        aid = packet["artifact"]
        api = f"actions/artifacts/{aid}"
        meta = json.loads(gh(api))
        job_meta = json.loads(gh(f"actions/jobs/{job}"))
        if (meta["workflow_run"]["id"] != run or job_meta["run_id"] != run
                or job_meta["conclusion"] != "success" or meta["digest"] != "sha256:" + packet["sha256"]
                or meta["workflow_run"]["head_sha"] != packet["commit"]
                or meta["name"] != f"w843-compact137-{label}-{packet['commit']}-{job_meta['run_attempt']}"):
            raise ValueError("original phase metadata differs: " + label)
        with TemporaryDirectory(dir=objects.parent) as temp:
            zipped = Path(temp) / "original.zip"
            with zipped.open("wb") as stream:
                subprocess.run(["gh", "api", "repos/tharunekam/math-work/" + api + "/zip"],
                               stdout=stream, check=True)
            with zipped.open("rb") as stream:
                fingerprint = sha256()
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    fingerprint.update(chunk)
                archive_digest = fingerprint.hexdigest()
            if zipped.stat().st_size != packet["bytes"] or archive_digest != packet["sha256"]:
                raise ValueError("original ZIP differs: " + label)
            with ZipFile(zipped) as archive:
                if archive.testzip() is not None:
                    raise ValueError("original ZIP CRC failure")
                env = json.loads(archive.read("environment.json"))
                names = archive.read("sources/modules.txt").decode().splitlines()
                expected = json.loads(archive.read("contract.json"))
                if (env["worker"] != packet["commit"] or env["label"] != label
                        or env["version"] != version or env["executable_sha256"] != compiler_hash
                        or names[:2] != ["WeightedCover", "HalfSpec137"]
                        or names[-1] != "Half137P" + label + "Root"):
                    raise ValueError("wrong imported source family")
                receipts = json.loads(archive.read("receipts/commands.json"))
                if json.loads(archive.read("receipts/success.json")) != {"modules":len(names),"theorems":4,"exit":0}:
                    raise ValueError("incomplete phase success record")
                if [row["module"] for row in receipts] != names or len(names) != len(set(names)):
                    raise ValueError("phase source/receipt order differs")
                archived_sources = json.loads(archive.read("source-hashes.json"))
                filenames = set(archive.namelist())
                for row in receipts:
                    name = row["module"]
                    if name not in source_hashes or not name.isidentifier():
                        raise ValueError("unexpected phase module")
                    source_digest = sha(archive.read("sources/" + name + ".lean"))
                    if (row["exit"] != 0 or row["source_sha256"] != source_digest
                            or archived_sources[name+".lean"] != source_digest or source_hashes[name] != source_digest
                            or "-DwarningAsError=true" not in row["command"]
                            or set(row["axioms"]) != set(expected.get(name, []))
                            or set(row["axioms"]) != set(contract.get(name, []))
                            or any(set(ax) - ALLOWED for ax in row["axioms"].values())):
                        raise ValueError("phase source or original axiom contract differs: " + name)
                    original_log = archive.read("receipts/" + name + ".log")
                    if b"warning:" in original_log or b"sorryAx" in original_log:
                        raise ValueError("unexpected phase diagnostic: " + name)
                    accepted = {}
                    for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
                        member = "objects/" + name + suffix
                        if member not in filenames:
                            continue
                        data = archive.read(member)
                        fingerprint = sha(data)
                        destination = objects / (name + suffix)
                        if destination.exists() and sha(destination.read_bytes()) != fingerprint:
                            raise ValueError("incompatible files for a shared checked module: " + name)
                        destination.write_bytes(data)
                        accepted[suffix] = fingerprint
                    if accepted.get(".olean") != row["olean_sha256"]:
                        raise ValueError("original .olean digest mismatch")
                    if name in recovered and name not in {"WeightedCover", "HalfSpec137"}:
                        raise ValueError("unexpected overlapping module")
                    recovered[name] = {"archive":aid, "source_sha256":source_digest, "objects":accepted,
                                       "axioms":row["axioms"], "original_log_sha256":sha(original_log)}
                manifests[label] = {"run":run,"job":job,"artifact":aid,"zip_sha256":archive_digest,
                                    "modules":len(names),"source_profile_sha256":env["source_sha256"]}
    remaining = [name for name in modules if name not in recovered]
    expected_remaining = {"Transport","Spec137","Witness137","QuadraticResidual","ParityQuotient",
                          "HalfTransport137","HalfCases137","Exact137"}
    if set(remaining) != expected_remaining:
        raise ValueError("unaccounted kernel inputs: " + repr(set(remaining) ^ expected_remaining))
    write(out / "imported.json", {"compiler":compiler_hash,"version":version,"archives":manifests,"modules":recovered})
    with TemporaryDirectory(dir=objects.parent) as temp:
        final = Path(temp)
        for name in remaining:
            shutil.copyfile(generated / (name+".lean"), final / (name+".lean"))
        (final / "modules.txt").write_text("\n".join(remaining)+"\n", encoding="utf-8", newline="\n")
        tail_contract = final / "contract.json"
        write(tail_contract, {name: contract[name] for name in remaining if name in contract})
        subprocess.run([sys.executable, "-I", str(checker), str(final), str(objects), str(out), str(tail_contract)], check=True)
    tail = read(out / "commands.json")
    if [row["module"] for row in tail] != remaining or any(row["exit"] != 0 for row in tail):
        raise ValueError("incomplete final source check")
    combined = {name:value["axioms"] for name,value in recovered.items()}
    combined.update({row["module"]:row["axioms"] for row in tail})
    if set(combined) != set(modules) or any(set(combined[n]) != set(contract.get(n, [])) for n in modules):
        raise ValueError("the full canonical theorem contract differs")
    write(out / "complete137.json", {"worker":os.environ["GITHUB_SHA"],"version":version,"exit":0,
                                     "modules":len(modules),"axiom_reports":sum(map(len,combined.values())),
                                     "declarations":combined["Exact137"]})


if __name__ == "__main__":
    main()
