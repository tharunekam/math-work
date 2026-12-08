"""Run one genuine stock check against the exact three-file submission branch."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import traceback

BASE = "240d9645938f397591611abef71160bea827a7bf"
CANDIDATE = "7b1db2540e5d46c55cfa1f207a7555646b8fe2aa"
TREE = "595fbf8a4bf6093be257464d2f8df3f6f4b1bfc6"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
WARM = "FormalConjectures.ErdosProblems.«1052»"
CASES = {'r11-1': ('Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H1.R1.H2.R1.H1',
           'proofs',
           '0dbde01cee5c0fbe5b91b200b453ea93853562ed',
           '032c664f3984c9ec1807a4352dc16ed2bf1d384294cf27c6f96de16130ebb44f',
           'a96522282ac0caea0b90ff46dd0c2f50345b9e8c'),
 'r11-2': ('Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H2.R1.H1.R1.H1',
           'proofs',
           '73b68f21bd8eb4f477c8ed93b249e8e2eaf79f7a',
           '532e961068589160883ef86ec0c714f217a1bd70dc5ec7ec6f3eb694eb64f85d',
           'ef960eac7f6797bd8e6a0d5d326bc1f360cf9a25'),
 'r11-3': ('Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H2.R1.H2.R1.H1',
           'proofs',
           '0ab3d763ad2c28bdb4fa826c0cd9b5d024736587',
           'b219488cc6ff49ed8d50f775633a238c1e2c55e3a8281e80ff45e9c360c37d89',
           '2ccfa1999f441ab848a9ab00012bbec785631c64')}
TOOL_BLOBS = {'data/catalog.json': '9c9b1d20803851094031450fef9edfa7c1ff393a',
 'data/extra.json': '59b2553869490d189666e27e2829ef474745ade8',
 'data/extra2.json': 'f1023327246b38c6ee483d1b18d4270071dc0b2d',
 'data/extra3.json.gz': '7668ef6da2e272c866a4a99fba4a81da7de9c635',
 'data/placeholders.json': 'c7e3a90b0b2fa2534c58799709dbd2416c98ab3a',
 'tools/check.sh': '811104a5e4640936c6756b6af84cebb84c13f9bc',
 'tools/lean_warm_modules.txt': '1fe15a62a823934a5301af63f1b2f6d130bd53fe',
 'tools/lint.py': '1de1860775096b64aa201a05483e73a5b8309d61',
 'tools/oma_audit.lean': '9015b86e89b0de2725b18088f46a3bdc330b3a7b',
 'tools/oma_stage.lean': 'e0e6064c6c70e6e184a9186571a4a4131bfc128b',
 'tools/proof_checkout.py': 'a76434322d636a059bee6892d474ebcd23d03242'}
ROOT = Path.cwd()
CHECKER = ROOT / "canonical"
FORMAL = ROOT / "formal"
HARNESS = ROOT / "harness"
RESULT = ROOT / "result"


def run(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True, encoding="utf-8").strip()


def git(repo, *args):
    return run("git", "-C", str(repo), *args)


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n", encoding="utf-8")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def inputs(key):
    name, folder, blob, digest, parent_blob = CASES[key]
    filename = name + ".lean"
    relative = f"{folder}/{filename}"
    proof = f"proofs/{filename}"
    parent = f"reductions/{name.rsplit('.', 1)[0]}.lean"
    research = git(HARNESS, "rev-parse", "HEAD")
    require(research == os.environ["GITHUB_SHA"], "research checkout differs from trigger")
    require(git(CHECKER, "rev-parse", "HEAD") == CANDIDATE, "wrong submission commit")
    require(git(CHECKER, "rev-parse", "HEAD^") == BASE, "wrong canonical parent source")
    require(git(CHECKER, "rev-parse", "HEAD^{tree}") == TREE, "wrong candidate tree")
    require(git(CHECKER, "rev-parse", "HEAD:"+parent) == parent_blob, parent)
    source = (CHECKER/relative).read_bytes()
    require(sha256(source).hexdigest() == digest, f"source SHA-256 mismatch: {relative}")
    require(git(CHECKER, "rev-parse", "HEAD:"+relative) == blob, "wrong source Git blob")
    covered = git(CHECKER, "ls-tree", "-r", "--name-only", BASE, "--", "proofs", "reductions", "disproofs")
    conflicts = [p for p in covered.splitlines() if p.split("/", 1)[1] == filename
                 or p.split("/", 1)[1].startswith(name+".R")]
    require(not conflicts, f"canonical answer or reduction already present: {conflicts}")
    helper = runpy.run_path(str(CHECKER/"tools/proof_checkout.py"))
    paths = helper["lint_prerequisites"](proof)
    previous = Path.cwd()
    try:
        os.chdir(CHECKER)
        helper["restore"](paths, "HEAD")
    finally:
        os.chdir(previous)
    ancestors = {}
    for path in paths:
        entry = git(CHECKER, "ls-tree", "HEAD", "--", path)
        if entry:
            ancestors[path] = entry.split()[2]
            require(git(CHECKER, "hash-object", path) == ancestors[path], path)
    require(ancestors.get(parent) == parent_blob, "wrong materialized parent")
    binding = dict(research_commit=research, canonical=BASE, candidate=CANDIDATE, tree=TREE, formal=FC, case=key, proof=proof,
                   source=relative, source_sha256=digest, source_blob=blob, parent=parent,
                   parent_blob=parent_blob, ancestors=ancestors, tools=TOOL_BLOBS)
    return binding, source


def warm():
    require(git(CHECKER, "rev-parse", "HEAD") == CANDIDATE, "wrong submission revision")
    require(git(CHECKER, "rev-parse", "HEAD^") == BASE, "wrong upstream revision")
    changed = git(CHECKER, "diff", "--name-only", BASE, CANDIDATE).splitlines()
    require(set(changed) == {"proofs/"+v[0]+".lean" for v in CASES.values()}, "unexpected file diff")
    require(git(FORMAL, "rev-parse", "HEAD") == FC, "wrong Formal Conjectures revision")
    for path, oid in TOOL_BLOBS.items():
        require(git(CHECKER, "hash-object", path) == oid, path)
        require(git(CHECKER, "rev-parse", "HEAD:"+path) == oid, path)
    require(json.loads((CHECKER/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == FC, "catalog")
    require((FORMAL/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "toolchain")
    require(sha256((FORMAL/"lake-manifest.json").read_bytes()).hexdigest() == MANIFEST, "lake manifest")
    require(git(FORMAL/".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB, "Mathlib")
    version = run("lean", "--version")
    require(LEAN in version and "4.33.1" in version, version)
    require(WARM in (CHECKER/"tools/lean_warm_modules.txt").read_text(encoding="utf-8").splitlines(), "warm target")
    save(RESULT/"common/bindings.json", dict(canonical=BASE, formal=FC, mathlib=MATHLIB,
         lean=version, tools=TOOL_BLOBS, manifest_sha256=MANIFEST, warm_target=WARM))
    # Match the two library entries tools/check.sh will need before its first build.
    config = FORMAL/"lakefile.toml"
    text = config.read_text(encoding="utf-8")
    for name in ("OMAStatements", "OMAReductions"):
        require(f'name = "{name}"' not in text, "unexpected preexisting OMA library")
        (FORMAL/name).mkdir(exist_ok=True)
        text += (f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\n'
                 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    config.write_text(text, encoding="utf-8")
    # Passing the literal module as one argv element preserves the quoted numeric namespace.
    with (RESULT/"common/fc1052.log").open("wb") as log:
        rc = subprocess.call(["lake", "build", WARM], cwd=FORMAL, stdout=log, stderr=subprocess.STDOUT)
    require(rc == 0, f"common build exited {rc}")


def stock(key):
    out = RESULT/key
    out.mkdir(parents=True, exist_ok=True)
    binding, raw = inputs(key)
    save(out/"bindings.json", binding)
    proof = binding["proof"]
    target = CHECKER/proof
    target.parent.mkdir(exist_ok=True)
    require(target.is_file() and target.read_bytes() == raw, f"candidate bytes differ: {target}")
    (out/"submitted.lean").write_bytes(raw)
    try:
        require(git(CHECKER, "hash-object", proof) == binding["source_blob"], "submitted blob mismatch")
        expected_target = "OMA.R_"+Path(binding["parent"]).stem.replace(".", "_")+".H1"
        with (out/"lint.json").open("wb") as log, (out/"lint.stderr").open("wb") as err:
            rc = subprocess.call([sys.executable, "-I", "tools/lint.py", proof, "data/catalog.json"],
                                 cwd=CHECKER, stdout=log, stderr=err)
        if rc == 0:
            lint = json.loads((out/"lint.json").read_bytes())
            require(lint.get("ok") and lint["target"] == expected_target and
                    lint["theorem"] == "OMA.solution" and lint["file"] == proof and
                    lint["prerequisite"] == binding["parent"], "lint identity mismatch")
            module = lint["imports"]
            with (out/"parent-build.log").open("wb") as log:
                stage_rc = subprocess.call(["/usr/bin/timeout", "120", "lean", "--run",
                    str(CHECKER/"tools/oma_stage.lean"), str(CHECKER), module, "--git"],
                    cwd=FORMAL, stdout=log, stderr=subprocess.STDOUT)
                build_rc = None
                if stage_rc == 0:
                    build_rc = subprocess.call(["/usr/bin/timeout", "1500", "lake", "build", module],
                                               cwd=FORMAL, stdout=log, stderr=subprocess.STDOUT)
            save(out/"parent-build.json", dict(module=module, stage_exit=stage_rc, build_exit=build_rc))
        # The genuine checker always decides the result, including after a failed prebuild.
        env = dict(os.environ, OMA_CHECK_GIT_SOURCE="1", OMA_FC=str(FORMAL))
        with (out/"check.stdout").open("wb") as stdout, (out/"check.stderr").open("wb") as stderr:
            rc = subprocess.call(["/usr/bin/bash", "tools/check.sh", proof, str(out/"verdict.json")],
                                 cwd=CHECKER, env=env, stdout=stdout, stderr=stderr)
        (out/"check.exit").write_text(str(rc)+"\n", encoding="utf-8")
        verdict = json.loads((out/"verdict.json").read_bytes())
        require(rc == 0 and verdict.get("ok") and verdict.get("verdict") == "accepted"
                and verdict.get("file") == proof and verdict.get("theorem") == "OMA.solution"
                and verdict.get("target") == expected_target, f"stock result: {verdict.get('verdict')}, rc={rc}")
    finally:
        require(target.read_bytes() == raw, "checker changed submission bytes")


def main():
    mode, *rest = sys.argv[1:]
    if os.name == "nt":
        # Use the same MSYS executables for the checker, git, timeout, and its Python helpers.
        rel = Path(__file__).relative_to(ROOT).as_posix()
        shell = 'export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8; exec /usr/bin/python3 -I "$@"'
        cmd = [r"C:\msys64\usr\bin\bash.exe", "--noprofile", "--norc", "-c", shell, "four-stock", rel, mode, *rest]
        return subprocess.call(cmd, env=dict(os.environ, MSYSTEM="MSYS", CHERE_INVOKING="1", PYTHONUTF8="1"))
    key = rest[0] if mode == "case" else "common"
    try:
        if mode == "warm":
            warm()
        elif mode == "case" and key in CASES:
            stock(key)
        else:
            raise ValueError(f"unexpected mode or case: {sys.argv[1:]}")
    except Exception:
        message = traceback.format_exc()
        (RESULT/key).mkdir(parents=True, exist_ok=True)
        (RESULT/key/"runner-error.txt").write_text(message, encoding="utf-8")
        print(message, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
