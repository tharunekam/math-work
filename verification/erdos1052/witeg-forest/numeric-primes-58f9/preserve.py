#!/usr/bin/env python3
"""Preserve and rebind one job's exact H3 setup; never replace or modify stock proof inputs."""
from pathlib import Path
import hashlib, io, json, os, subprocess, sys, tarfile

PINS = json.loads("{\"official_base\":\"679604ac18d66967a381c1e89c5b0d2c67712bf9\",\"reference_checked_commit\":\"315678bc25db214915abf4dfe85d5440c4ffdcd9\",\"expected_checked_tree\":\"846df36de296f46a9c2b66673709da23f4107d16\",\"candidate_file\":\"proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean\",\"candidate_git_blob\":\"9e292f19a977978d8dc4a9fc75222d7b44f4ad1a\",\"candidate_sha256\":\"8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399\",\"candidate_bytes\":497371,\"formal_commit\":\"9097e2f90e66d2f6244209cb1c07f7120d17ec53\",\"lean_commit\":\"819816b2e0a3bf405af45ae5c7af2491d8f5bee6\",\"lake_config_sha256\":\"94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c\",\"prime_cases_sha256\":\"95dbd2e036f3d7138917cdccda5b55e67d4cd44eb6dcc065d9ea8241a645676f\",\"packages\":{\"mathlib\":\"0df444a360eaa60ab8c11dca51a86af692955474\",\"plausible\":\"b7eb3304aeae834b12dda98993a37f6a41f6f0bb\",\"LeanSearchClient\":\"5f4d51b81cbd3f6b32b156bfad9056621a040404\",\"importGraph\":\"16f02aa7642864af59f1ff0e384a015994db9118\",\"proofwidgets\":\"4be2e3d5087eeb272cf5a8853b8f9dd025ef5957\",\"aesop\":\"3448c0bcc5ce01b2d1546e483ec3620e32df3d0e\",\"Qq\":\"92c15be17b7caf78c2ad767ec40f89052d908d81\",\"batteries\":\"4488d40d070b9700d4d5a6aa342f0d40c31b2a2d\",\"Cli\":\"6130a47896ce867c6a4a55373441e59e565bad0f\"},\"ancestors\":[{\"source\":\"reductions/Erdos1052.erdos_1052.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1\",\"git_blob\":\"10c01c7ff558c9e08596993653aaa0a764ad4189\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1\",\"git_blob\":\"9a775dfe13dc1cb9b6a25ce9198272af8b55f882\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1\",\"git_blob\":\"bdba04464ad637038212f8662c190f08cdf74077\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1\",\"git_blob\":\"680f66c71e57ae14821569f8d404fff379496404\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1\",\"git_blob\":\"45693c5e2406ee85567c60885f15dfabfb05308c\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1\",\"git_blob\":\"6749b7d479104e1cb4ce76997a4b44c17f0fc9e1\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2\",\"git_blob\":\"7557a36b223217b7e4f5e979d16827ab9dac20a4\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1\",\"git_blob\":\"aa7d9c0cbbeb3fe7db2bcb7aa70a9763d624a7e9\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1\",\"git_blob\":\"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a\"}],\"checker_files\":[\"tools/check.sh\",\"tools/lint.py\",\"tools/proof_checkout.py\",\"tools/oma_stage.lean\",\"tools/oma_guard.lean\",\"tools/oma_audit.lean\",\"data/catalog.json\"],\"unchanged_stock_limits\":{\"stage_seconds\":60,\"import_build_seconds\":1200,\"candidate_seconds\":1800}}")
CANONICAL = json.loads("{\"tools/check.sh\":{\"bytes\":23768,\"git_blob\":\"84414348e06261a37e47ac0973cc387e8e8ec182\",\"sha256\":\"8ef391e77a1382cbb5089ff726b5632add236bfc97e76b48f471bd4329cffa98\"},\"tools/lint.py\":{\"bytes\":36509,\"git_blob\":\"1de1860775096b64aa201a05483e73a5b8309d61\",\"sha256\":\"177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f\"},\"tools/proof_checkout.py\":{\"bytes\":2185,\"git_blob\":\"a76434322d636a059bee6892d474ebcd23d03242\",\"sha256\":\"138598dcd3775f86855808a73f195787438758b8ad52289a773706e3bde853b1\"},\"tools/oma_stage.lean\":{\"bytes\":3990,\"git_blob\":\"e0e6064c6c70e6e184a9186571a4a4131bfc128b\",\"sha256\":\"ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4\"},\"tools/oma_guard.lean\":{\"bytes\":7009,\"git_blob\":\"b706f59bb5a3532a0bbff16dc0ca4003d4095aa2\",\"sha256\":\"026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f\"},\"tools/oma_audit.lean\":{\"bytes\":2563,\"git_blob\":\"9015b86e89b0de2725b18088f46a3bdc330b3a7b\",\"sha256\":\"d473a98797e10a52126c5960dcdd64c54fe1fb85124b8c4abecb6428d8da820f\"},\"data/catalog.json\":{\"bytes\":3585891,\"git_blob\":\"9c9b1d20803851094031450fef9edfa7c1ff393a\",\"sha256\":\"c7302b2a3c6110f884b380a4d9b26743a9e88dd47e6b8e3829fd575f4083e015\"},\"reductions/Erdos1052.erdos_1052.R1.lean\":{\"bytes\":16852,\"git_blob\":\"10c01c7ff558c9e08596993653aaa0a764ad4189\",\"sha256\":\"d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.lean\":{\"bytes\":94922,\"git_blob\":\"9a775dfe13dc1cb9b6a25ce9198272af8b55f882\",\"sha256\":\"7c7d824d3e16d1aabfba8378f1c9ad49c91321e5cdfcf2f92221226ff99aac9a\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean\":{\"bytes\":51126,\"git_blob\":\"bdba04464ad637038212f8662c190f08cdf74077\",\"sha256\":\"6976abc847d992b868eb04c6ec08f8b6918b1959843fa3ba1c9fd1a548ed23ef\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean\":{\"bytes\":85121,\"git_blob\":\"680f66c71e57ae14821569f8d404fff379496404\",\"sha256\":\"bf25d5c712ed8dee7115eb570e46a89879e9d7288b8ba4aeea1e76425bb392e6\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean\":{\"bytes\":179768,\"git_blob\":\"45693c5e2406ee85567c60885f15dfabfb05308c\",\"sha256\":\"39fa14c262ea48d2ab7e52b28eed252c77dbfb40037d4b140a1631b91eddd847\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean\":{\"bytes\":21934,\"git_blob\":\"6749b7d479104e1cb4ce76997a4b44c17f0fc9e1\",\"sha256\":\"080072bb553096324ffb086160728b4ce687525f605d333e2f083eb34302902a\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean\":{\"bytes\":63989,\"git_blob\":\"7557a36b223217b7e4f5e979d16827ab9dac20a4\",\"sha256\":\"4d4ba82a1da9c53f22255ca5fa310a2a9e4f3b34848ce3d9c7394bbe14d70b71\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.lean\":{\"bytes\":19741,\"git_blob\":\"aa7d9c0cbbeb3fe7db2bcb7aa70a9763d624a7e9\",\"sha256\":\"23e0c7415d4a7987eafa048c48f54d435aac927b9fe0454adbfaed89ae1dff9a\"},\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean\":{\"bytes\":8133,\"git_blob\":\"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a\",\"sha256\":\"708988dcadb83915d26350370cdff2562b5d67608e1d9f5b2580059d718a7df4\"}}")
RUNNER = "verification/erdos1052/witeg-forest/numeric-primes-58f9/stock.sh"
HELPER = "verification/erdos1052/witeg-forest/numeric-primes-58f9/preserve.py"
SAMPLER = "verification/erdos1052/witeg-forest/numeric-primes-58f9/sample.py"
WORKFLOW = ".github/workflows/erdos1052-h3-numeric-primes.yml"
CANDIDATE = "lemmas/numeric-primes-58f9/Registered.lean"
PRIME = "lemmas/numeric-primes-58f9/PrimeCases.lean"

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def git_bytes(repo, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", "HEAD:" + path])

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def byte_info(data):
    return {"bytes": len(data), "git_blob": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest()}

def native_records(formal, pins):
    paths = {}
    expected = set()
    for row in pins["ancestors"]:
        rel = row["module"].replace(".", "/")
        source = formal / (rel + ".lean")
        expected.add(source.name)
        require(byte_info(source.read_bytes()) == CANONICAL[row["source"]], "staged source: " + rel)
        trace = formal / ".lake/build/lib/lean" / (rel + ".trace")
        require(json.loads(trace.read_text())["synthetic"] is False, "synthetic trace: " + rel)
        items = [source]
        for facet_root in (".lake/build/lib/lean", ".lake/build/ir"):
            stem = formal / facet_root / rel
            items.extend(p for p in stem.parent.glob(stem.name + ".*") if p.is_file())
        for p in items:
            require(not p.is_symlink() and p.resolve().is_relative_to(formal.resolve()), "unsafe native path")
            name = p.relative_to(formal).as_posix()
            require(name not in paths, "duplicate native path: " + name)
            paths[name] = {"path": name, "bytes": p.stat().st_size, "sha256": digest(p)}
        require(".lake/build/lib/lean/" + rel + ".olean" in paths, "missing main native object: " + rel)
    require({p.name for p in (formal / "OMAReductions").glob("*.lean")} == expected, "staged module set")
    return paths

def bind(root):
    result, formal, official, research = (root / d for d in ("result", "formal", "official", "candidate"))
    pins = json.loads((result / "exact-source-binding.json").read_text())
    for key, value in PINS.items():
        require(pins.get(key) == value, "fixed pin mismatch: " + key)
    require(pins.get("actual_source_files") == CANONICAL, "canonical byte baseline mismatch")
    checked = git(official, "rev-parse", "HEAD")
    require(checked == pins["observed_checked_commit"] == (result / "checked-commit.txt").read_text().strip(), "checked commit")
    require(git(official, "rev-parse", "HEAD^") == PINS["official_base"] ==
            (result / "upstream-commit.txt").read_text().strip(), "canonical parent")
    require(git(official, "rev-parse", "HEAD^{tree}") == PINS["expected_checked_tree"], "checked tree")
    require(git(official, "diff", "--name-status", "HEAD^", "HEAD") == "A\t" + PINS["candidate_file"], "single proof diff")
    require((result / "diff.txt").read_text().strip() == "A\t" + PINS["candidate_file"], "stored diff")
    research_head = git(research, "rev-parse", "HEAD")
    require(research_head == (result / "research-commit.txt").read_text().strip(), "research commit")
    if os.environ.get("GITHUB_SHA"):
        require(research_head == os.environ["GITHUB_SHA"], "triggering commit")
    proof = (official / PINS["candidate_file"]).read_bytes()
    require(proof == git_bytes(official, PINS["candidate_file"]) == (research / CANDIDATE).read_bytes(), "candidate bytes")
    require(byte_info(proof) == {"bytes": PINS["candidate_bytes"], "git_blob": PINS["candidate_git_blob"],
                                 "sha256": PINS["candidate_sha256"]}, "candidate binding")
    for path in (CANDIDATE, PRIME, RUNNER, HELPER, SAMPLER, WORKFLOW):
        require((research / path).read_bytes() == git_bytes(research, path), "research source: " + path)
    require(digest(research / PRIME) == PINS["prime_cases_sha256"], "prime source")
    require((formal / "PrimeCases.lean").read_bytes() == (research / PRIME).read_bytes(), "compiled prime input")
    for path, info in CANONICAL.items():
        data = (official / path).read_bytes()
        require(data == git_bytes(official, path) and byte_info(data) == info, "canonical source: " + path)
    require(git(formal, "rev-parse", "HEAD") == PINS["formal_commit"], "formal revision")
    for name, revision in PINS["packages"].items():
        repo = formal / ".lake/packages" / name
        require(git(repo, "rev-parse", "HEAD") == revision, "package revision: " + name)
        subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    subprocess.run(["git", "-C", str(formal), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    require(PINS["lean_commit"] in subprocess.check_output(["lean", "--version"], text=True), "compiler")
    require(digest(formal / "lakefile.toml") == PINS["lake_config_sha256"], "stock Lake configuration")
    require((result / "ancestor-warm-exit.txt").read_text().strip() == "0", "warm exit")
    records = native_records(formal, pins)
    old = json.loads((result / "ancestor-native-manifest.json").read_text())
    indexed = {row["path"]: row for row in old}
    require(len(indexed) == len(old) and records == indexed, "native set or byte digest changed")
    return pins, records, research_head, checked

def payload(root, records):
    files = {}
    for name in records:
        files["formal/" + name] = root / "formal" / name
    for name in ("lakefile.toml", "PrimeCases.lean", "PrimeCases.olean", "AuditPrimeCases.lean"):
        files["formal/" + name] = root / "formal" / name
    for name in (*CANONICAL, PINS["candidate_file"]):
        files["official/" + name] = root / "official" / name
    for name in (CANDIDATE, PRIME, RUNNER, HELPER, SAMPLER, WORKFLOW):
        files["candidate/" + name] = root / "candidate" / name
    for name in ("ancestor-native-manifest.json", "ancestor-no-build.log", "ancestor-stage.log",
                 "ancestor-warm-exit.txt", "ancestor-warm-resources.txt", "ancestor-warm.log",
                 "cache.log", "checked-commit.txt", "diff.txt", "exact-source-binding.json",
                 "lean-version.txt", "lint.json", "prime-cases-axioms.log", "prime-cases-compile.log",
                 "prime-cases-kernel.log", "research-commit.txt", "runner-resources.txt",
                 "sha256.txt", "upstream-commit.txt"):
        files["result/" + name] = root / "result" / name
    for name, path in files.items():
        require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve()), "unsafe or absent payload: " + name)
    return files

def main(root, mode):
    require(mode in ("archive", "rebind"), "expected archive or rebind")
    pins, records, research, checked = bind(root)
    files = payload(root, records)
    inventory = {name: {"bytes": p.stat().st_size, "sha256": digest(p)} for name, p in sorted(files.items())}
    packet = {"schema": "h3-setup-payload-v1", "research_commit": research,
              "checked_commit": checked, "official_base": PINS["official_base"],
              "checked_tree": PINS["expected_checked_tree"], "native_records": len(records),
              "payload_files": inventory, "stock_verdict": "not run at setup checkpoint"}
    directory = root / "setup-proof"
    manifest = directory / "setup-manifest.json"
    archive = directory / "setup-payload.tar"
    if mode == "archive":
        directory.mkdir(exist_ok=False)
        manifest.write_text(json.dumps(packet, indent=2) + "\n")
        with tarfile.open(archive, "w", dereference=True) as out:
            for name, path in sorted(files.items()):
                out.add(path, arcname=name, recursive=False)
            out.add(manifest, arcname="setup-manifest.json", recursive=False)
        with tarfile.open(archive, "r") as check:
            members = check.getmembers()
            require(len(members) == len(files) + 1 and all(m.isfile() for m in members), "archive count or type")
            require({m.name for m in members} == set(files) | {"setup-manifest.json"}, "archive contents")
            for member in members:
                with check.extractfile(member) as stream:
                    actual = hashlib.file_digest(stream, "sha256").hexdigest()
                expected = digest(manifest) if member.name == "setup-manifest.json" else inventory[member.name]["sha256"]
                require(actual == expected, "archived bytes: " + member.name)
        (directory / "SHA256SUMS").write_text("".join(digest(p) + "  " + p.name + "\n" for p in (manifest, archive)))
        print("H3_SETUP archived", len(files), "source/native/log payloads; tar SHA256", digest(archive), flush=True)
    else:
        require(packet == json.loads(manifest.read_text()), "setup payload binding changed")
        subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=directory, check=True)
        print("H3_SETUP post-upload rebind passed", checked, "native records", len(records), flush=True)

if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), sys.argv[2])
