"""Read-only verification of W9061629's reduction of W9061580's Erdős 107 proof."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parents[4]
CHECKER = ROOT / "canonical"
FORMAL = ROOT / "formal"
RESULT = ROOT / "results"
LEAF = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
PROOF = f"proofs/{LEAF}.lean"
MODULE = "OMAReductions.R_" + LEAF.rsplit(".", 1)[0].replace(".", "_")
TARGET = "OMA." + MODULE.split(".", 1)[1] + ".H2"
VARIANT = os.environ.get("E107_VARIANT", "structural")
if VARIANT == "structural":
    SOURCE = "verification/e107-reduced-9538/structural-candidate"
    SOURCE_COMMIT = "231fd562ab64d656ec5cd74ba70036cc59fab100"
    DIGEST = "beb025d50e57fe2386c443437081ffdd682de3be256e6454fa26b090c63c9300"
    BLOB = "cfb8a4374b6e5ca818bd216601f1205242a5949f"
    SIZE = 423731
    MANIFEST_NAME = "manifest.json"
elif VARIANT == "hybrid":
    SOURCE = "verification/e107-reduced-9538/hybrid-candidate"
    SOURCE_COMMIT = "5fefbeb63f7ea739a4251fd308abdab91d36c05b"
    DIGEST = "9dc0a4b2b8a3b3e4de4b8fd0a75a7db2e663d9bf90a9dbb618cd30065799403f"
    BLOB = "1a3aa2219b5107c50d3250f73a970304d3cea47d"
    SIZE = 522886
    MANIFEST_NAME = "hybrid-replay.json"
elif VARIANT == "optimized-32":
    SOURCE = "verification/e107-reduced-9538/optimized-decisions/sess-20261209-0333-bdd2/partitioned"
    SOURCE_COMMIT = "698545d07be170beed0b892efae8ac858d6c4979"
    DIGEST = "cff669a938fbfd4241e7d4efafb65f59e1b6a52157dc684268cd51004c36e258"
    BLOB = "01edc713254014bdc2e59d9920dd8bdddfc06a00"
    SIZE = 383326
    MANIFEST_NAME = "manifest.json"
elif VARIANT == "split-42":
    SOURCE = "verification/e107-reduced-9538/one-split/sess-20261209-0333-bdd2/registered"
    SOURCE_COMMIT = "5f7caee863704c244145fe84a90e180e76212c8d"
    DIGEST = "26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb"
    BLOB = "e846137a754b69cb4dfec5e82ffae9845a6d5c78"
    SIZE = 413309
    MANIFEST_NAME = "manifest.json"
else:
    raise ValueError(f"Unknown Erdős 107 certificate: {VARIANT}")
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
ANCESTORS = [
    "450ebf77119b3a46635cdb3ba0c66bdd64a19157",
    "b629ceeeb32fd83794cc09c9fc7c662c962f6c58",
    "16c2bcc3ecd538d426874ee92389e00bd2869336",
    "4aa9ea5ac3a1d47b12cfa777b1766ebb03b7bda7",
    "82e0879556188408715b1695157e49249c5f7f10",
    "d059dd3b395b1106ce8620566f0614a5247c4f27",
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def save(name, value):
    (RESULT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    prefix = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(prefix + data).hexdigest()


def at_head(repo, path):
    data = (repo / path).read_bytes()
    oid = git(repo, "rev-parse", "HEAD:" + path)
    require(git_blob(data) == oid, f"working copy differs from HEAD: {path}")
    return {"blob": oid, "bytes": len(data), "sha256": digest(data)}


def bind():
    author = ROOT / "author"
    require(git(author, "rev-parse", "HEAD") == SOURCE_COMMIT, "wrong author revision")
    require(git(ROOT / "harness", "rev-parse", "HEAD") == os.environ["DRIVER_COMMIT"],
            "wrong verifier revision")
    require(not git(CHECKER, "ls-tree", "HEAD", "--", PROOF),
            "the exact canonical proof already exists")
    require(git(FORMAL, "rev-parse", "HEAD") == FC, "wrong Formal Conjectures")
    source = (author / SOURCE / PROOF).read_bytes()
    require(len(source) == SIZE and digest(source) == DIGEST and git_blob(source) == BLOB,
            "wrong proof bytes")
    require(at_head(author, SOURCE + "/" + PROOF)["blob"] == BLOB, "wrong author blob")
    manifest = json.loads((author / SOURCE / MANIFEST_NAME).read_bytes())
    if VARIANT == "hybrid":
        require((manifest["hybridSHA256"], manifest["hybridGitBlob"], manifest["casesChecked"],
                 manifest["directCaseCount"], manifest["reconstructedCaseCount"]) ==
                (DIGEST, BLOB, 990, 101, 889), "wrong hybrid certificate manifest")
    else:
        require((manifest["source_sha256"], manifest["bytes"], manifest["registered_parent"]) ==
                (DIGEST, len(source), "import " + MODULE), "wrong candidate manifest")
    require(source.splitlines()[0] == ("import " + MODULE).encode(), "wrong registered import")
    inputs = {}
    chunks = LEAF.split(".")
    reductions = ["reductions/" + ".".join(chunks[:index + 1]) + ".lean"
                  for index, part in enumerate(chunks) if part == "R1"]
    require(len(reductions) == len(ANCESTORS), "wrong ancestry")
    for path, expected in zip(reductions, ANCESTORS):
        inputs[path] = at_head(CHECKER, path)
        require(inputs[path]["blob"] == expected, f"registered ancestor changed: {path}")
    for path in ("tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_audit.lean",
                 "tools/proof_checkout.py", "data/catalog.json", "data/extra.json",
                 "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json"):
        inputs[path] = at_head(CHECKER, path)
    catalog = json.loads((CHECKER / "data/catalog.json").read_bytes())
    require(catalog["meta"]["upstreamCommit"] == FC, "canonical catalog updated its dependency")
    require((FORMAL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1" and
            digest((FORMAL / "lake-manifest.json").read_bytes()) == MANIFEST, "wrong lake pins")
    save("binding.json", {"canonical": git(CHECKER, "rev-parse", "HEAD"), "driver": os.environ["DRIVER_COMMIT"],
         "author_commit": SOURCE_COMMIT, "author_path": SOURCE + "/" + PROOF, "sha256": DIGEST,
         "blob": BLOB, "formal": FC, "target": TARGET, "inputs": inputs, "manifest": manifest})
    for path in reductions + ["tools/check.sh", "tools/lint.py", "tools/oma_stage.lean",
                              "tools/oma_audit.lean", "tools/proof_checkout.py"]:
        out = RESULT / "trusted-inputs" / path
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(CHECKER / path, out)
    shutil.copyfile(author / SOURCE / MANIFEST_NAME, RESULT / "author-manifest.json")
    (RESULT / "submitted.lean").write_bytes(source)
    (CHECKER / "proofs").mkdir(exist_ok=True)
    (CHECKER / PROOF).write_bytes(source)
    require(not git(CHECKER, "diff", "--name-only", "HEAD", "--", "tools", "data", "reductions"),
            "canonical checker, data or reduction modified")


def deps():
    packages = {}
    for item in json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]:
        revision = git(FORMAL / ".lake/packages" / item["name"], "rev-parse", "HEAD")
        require(revision == item["rev"], f"wrong revision of {item['name']}")
        packages[item["name"]] = revision
    require(packages["mathlib"] == MATHLIB, "wrong Mathlib")
    save("dependency-pins.json", packages)


def verify():
    # The checker nests POSIX Python snippets containing absolute POSIX paths.
    # MSYS2 supplies all of bash, python3, git and timeout from the same runtime.
    if os.name == "nt":
        command = ('export PATH="/usr/bin:$(cygpath -u "$E107_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8; '
                   'cd "$(cygpath -u "$GITHUB_WORKSPACE")"; '
                   'exec /usr/bin/python3 -I harness/verification/e107-reduced-9538/stock-host/verify.py check')
        env = dict(os.environ, MSYSTEM="MSYS", CHERE_INVOKING="1")
        subprocess.run([r"C:\msys64\usr\bin\bash.exe", "--noprofile", "--norc", "-c", command],
                       env=env, check=True)
        return
    proof = CHECKER / PROOF
    require(digest(proof.read_bytes()) == DIGEST, "submitted file changed")
    binding = json.loads((RESULT / "binding.json").read_bytes())
    for path, row in binding["inputs"].items():
        require(at_head(CHECKER, path) == row, f"trusted input changed: {path}")
    require(git(CHECKER, "rev-parse", "HEAD") == binding["canonical"], "checker revision changed")
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("4.33.1" in version and LEAN in version, version)
    binaries = {cmd: shutil.which(cmd) for cmd in ("bash", "python3", "git", "timeout", "lake", "lean")}
    if sys.platform.startswith(("msys", "cygwin")):
        require(all(Path(binaries[cmd]).resolve().parent == Path("/usr/bin").resolve()
                    for cmd in ("bash", "python3", "git", "timeout")), "mixed POSIX runtimes")
    save("checker-environment.json", {"version": version.strip(), "platform": sys.platform,
                                      "executables": binaries})
    env = dict(os.environ, OMA_FC=str(FORMAL))
    with (RESULT / "lint.json").open("wb") as stdout, (RESULT / "lint.stderr").open("wb") as stderr:
        subprocess.run(["python3", "-I", "tools/lint.py", PROOF, "data/catalog.json"],
                       cwd=CHECKER, env=env, stdout=stdout, stderr=stderr, check=True)
    lint = json.loads((RESULT / "lint.json").read_bytes())
    require(lint["ok"] and not lint["errors"] and lint["imports"] == MODULE and
            lint["target"] == TARGET and lint["theorem"] == "OMA.solution" and
            lint["file"] == PROOF and lint["prerequisite"] == "reductions/" + LEAF.rsplit(".", 1)[0] + ".lean",
            "lint target mismatch")
    command = ["bash", "tools/check.sh", PROOF, str(RESULT / "official-verdict.json")]
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    with (RESULT / "checker.stdout").open("wb") as stdout, (RESULT / "checker.stderr").open("wb") as stderr:
        completed = subprocess.run(command, cwd=CHECKER, env=env, stdin=subprocess.DEVNULL,
                                   stdout=stdout, stderr=stderr)
    verdict_file = RESULT / "official-verdict.json"
    verdict = {}
    if verdict_file.is_file() and verdict_file.stat().st_size:
        try:
            verdict = json.loads(verdict_file.read_bytes())
        except ValueError as exc:
            verdict = {"malformed_verdict": str(exc)}
    receipt = {"start_utc": start, "duration_seconds": round(time.monotonic()-tick, 2),
               "command": command, "cwd": str(CHECKER), "exit_code": completed.returncode,
               "source_sha256": DIGEST, "canonical": binding["canonical"], "formal": FC,
               "lean": LEAN, "mathlib": MATHLIB, "target": TARGET, "verdict": verdict}
    receipt["passed"] = (completed.returncode == 0 and verdict.get("ok") is True and
                         verdict.get("verdict") == "accepted" and verdict.get("target") == TARGET and
                         verdict.get("file") == PROOF and verdict.get("theorem") == "OMA.solution" and
                         verdict.get("errors") == [])
    save("receipt.json", receipt)
    print(json.dumps(receipt, ensure_ascii=False), flush=True)
    require(receipt["passed"], "stock checker did not accept the exact target")


if __name__ == "__main__":
    RESULT.mkdir(exist_ok=True)
    mode = sys.argv[1]
    try:
        {"bind": bind, "deps": deps, "check": verify}[mode]()
    except Exception:
        message = traceback.format_exc()
        (RESULT / (mode + "-error-" + sys.platform + ".txt")).write_text(message, encoding="utf-8")
        print(message, file=sys.stderr)
        sys.exit(1)
