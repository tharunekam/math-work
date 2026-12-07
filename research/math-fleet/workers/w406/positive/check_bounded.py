"""Check an exact W406 candidate with the unchanged canonical batch sandbox."""
from datetime import datetime, timezone
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT_ID = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
FIRST = ROOT_ID + ".R1"
SECOND = FIRST + ".H1.R1"
THIRD = SECOND + ".H1.R1"
PRIME127 = THIRD + ".H3.R1"
PRIME103 = THIRD + ".H1.R1"
REDUCTION_BLOBS = {
    "reductions/" + PRIME103 + ".lean": "6566716161425630603e5ebdc503c64c0fae24d2",
    "reductions/" + FIRST + ".lean": "a85f570615805b4f734d39b1c2969d3d8f81d114",
    "reductions/" + SECOND + ".lean": "1ce2e027d15076584ddcfa6f388426afd6daffd3",
    "reductions/" + THIRD + ".lean": "d7c48970484c78e99cf8bd3caf66fddbaaeb9721",
    "reductions/" + PRIME127 + ".lean": "512b1e587343b3b3c0e9f514e57f17aa3b7cd7df",
}
ARM_BLOBS = {
    "prime61-h1": ("H1", "2b844722af6310adfc12e9bbd9c28647f8cae1ac", 332108),
    "prime61-h2": ("H2", "9ed4ba544abde07465657e57f67f2b29531644fa", 147110),
    "prime61-h3": ("H3", "a41096beb0039065e6c9b933557a5834ea8c64d3", 329320),
}
SOURCE_ROOT = "research/math-fleet/workers/w406/positive"
COMPACT_REVISION = "f8aa34975f03fffdb9411f5b91f659a4d8f4f58e"
COMPACT_BLOB = "1b3985e50498631e397e37f39416d84b1b78d6ef"
COMPACT_SHA256 = "efdba341393fcf89c3316f2f89bf80a1754363bf7095e4552da54d69edb5935e"


def git(repo, *args):
    return subprocess.run(
        ["git", *args], cwd=repo, check=True, capture_output=True, text=True
    ).stdout.strip()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


FOUR_PARENT_LEAVES = {"prime103-h1", "prime103-h2"}
TWO_POSITIVE_MODES = {'prime103-two-h2', 'prime103-two-h1', 'prime103-two'}
TWO_POSITIVE_SOURCES = {
    "reductions/" + PRIME103 + ".lean": ('3330b15155aad57666b5d7bdf699cbbcc6086e59', 'a0a8c0b463bce259ae3a9e5f31f08eafd0719fa660472246e40c1842857f2afe', 483928),
    "proofs/" + PRIME103 + ".H1.lean": ("025cb031cc146c7dd2373f79ddc833ad606d7dd7", "b853dca096571568e4dac32c315837964861ee62e330a3cb090aaf07058574bb", 464472),
    "proofs/" + PRIME103 + ".H2.lean": ("5941ccc642965ce417d3d7dcfede0f685565920b", "eed0067d749ae6098101c608312eab572be9bf62f33f02b23673e1c1a0b37a4b", 220203),
}


def selected_sources(workspace, mode):
    if mode == "ranked-divisors":
        return [(workspace / "work", "compact-release/isolated-ranked/complete-divisors", "proofs/" + ROOT_ID + ".lean")]
    if mode == "ranked-lifted":
        return [(workspace / "work", "compact-release/isolated-ranked", "proofs/" + ROOT_ID + ".lean")]
    if mode == "ranked-cuts":
        return [(workspace / "work", "compact-release/deferred-checkpoints", "proofs/" + ROOT_ID + ".lean")]
    if mode == "outer61-proper":
        return [(workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
                (workspace / "work", "fallback/prime61-divisors", "proofs/" + FIRST + ".H2.lean")]
    if mode == "outer61-subset":
        return [(workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
                (workspace / "work", "fallback/separate-rows/subset-pruning", "proofs/" + FIRST + ".H2.lean")]
    if mode == "outer61-paged":
        return [(workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
                (workspace / "work", "fallback/separate-rows/paged", "proofs/" + FIRST + ".H2.lean")]
    if mode == "outer61-rows":
        return [(workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
                (workspace / "work", "fallback/separate-rows", "proofs/" + FIRST + ".H2.lean")]
    if mode == "outer61-deferred":
        return [(workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
                (workspace / "work", "compact-release/deferred-checkpoints/outer61", "proofs/" + FIRST + ".H2.lean")]
    if mode == "compact-cuts":
        return [(workspace / "cohort-source", "compact-release/cohorts", "proofs/" + ROOT_ID + ".lean")]
    if mode == "compact":
        return [(workspace / "candidate", "compact-release", "proofs/" + ROOT_ID + ".lean")]
    if mode == "finite47-hints":
        return [
            (workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
            (workspace / "work", "compact-release/isolated-ranked/complete-divisors/divisor-hints", "proofs/" + FIRST + ".H1.lean"),
        ]
    if mode == "finite47":
        return [
            (workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
            (workspace / "work", "fallback", "proofs/" + FIRST + ".H1.lean"),
        ]
    chain = [
        (workspace / "work", "fallback", "reductions/" + FIRST + ".lean"),
        (workspace / "work", "prime47", "reductions/" + SECOND + ".lean"),
        (workspace / "work", "prime61/small-horizon", "reductions/" + THIRD + ".lean"),
    ]
    if mode == "tail103-divisors":
        return [*chain[:2], (workspace / "work", "prime47/isolated/divisor-decisions", "proofs/" + SECOND + ".H2.lean")]
    if mode == "tail103-split":
        return [*chain[:2], (workspace / "work", "prime47/isolated/per-exponent", "proofs/" + SECOND + ".H2.lean")]
    if mode == "tail103":
        return [*chain[:2], (workspace / "work", "prime47/isolated", "proofs/" + SECOND + ".H2.lean")]
    if mode in FOUR_PARENT_LEAVES:
        child = "H" + mode[-1]
        return [*chain, (workspace / "work", "prime61/next-frontiers", "reductions/" + PRIME103 + ".lean"),
                (workspace / "work", "prime61/two-positive", "proofs/" + PRIME103 + "." + child + ".lean")]
    if mode in TWO_POSITIVE_MODES:
        chain.append((workspace / "work", "prime61/two-positive", "reductions/" + PRIME103 + ".lean"))
        if mode != "prime103-two":
            child = "H" + mode[-1]
            chain.append((workspace / "work", "prime61/two-positive", "proofs/" + PRIME103 + "." + child + ".lean"))
        return chain
    if mode in {"prime103-h3", "prime103-h4"}:
        child = "H" + mode[-1]
        return [*chain, (workspace / "work", "prime61/next-frontiers", "reductions/" + PRIME103 + ".lean"),
                (workspace / "work", "prime61/prime103-children", "proofs/" + PRIME103 + "." + child + ".lean")]
    if mode == "prime257-isolated":
        return [*chain, (workspace / "work", "prime61/next-frontiers", "reductions/" + PRIME127 + ".lean"),
                (workspace / "work", "prime61/prime127-children/isolated", "proofs/" + PRIME127 + ".H3.lean")]
    if mode in {"prime127-h1", "prime127-h2", "prime127-h3", "prime127-h4"}:
        child = "H" + mode[-1]
        return [*chain, (workspace / "work", "prime61/next-frontiers", "reductions/" + PRIME127 + ".lean"),
                (workspace / "work", "prime61/prime127-children", "proofs/" + PRIME127 + "." + child + ".lean")]
    if mode == "prime383":
        chain.extend([
            (workspace / "work", "prime61/next-frontiers", "reductions/" + PRIME127 + ".lean"),
            (workspace / "work", "prime61/prime383/direct", "proofs/" + PRIME127 + ".H1.lean"),
        ])
    if mode in ARM_BLOBS:
        child = ARM_BLOBS[mode][0]
        folder = "prime61/rescaled" if mode == "prime61-h2" else "prime61/reflected"
        chain.append((workspace / "work", folder, "proofs/" + THIRD + "." + child + ".lean"))
    return chain


def stage(workspace):
    mode = os.environ["MODE"]
    canonical = workspace / "canonical"
    results = workspace / "results"
    results.mkdir(exist_ok=True)
    if mode not in {"compact", "compact-cuts", "ranked-cuts", "ranked-lifted", "ranked-divisors", "finite47", "finite47-hints", "prime61", "prime383", "tail103", "tail103-split", "tail103-divisors", "outer61-deferred", "outer61-rows", "outer61-paged", "outer61-proper", "outer61-subset", "prime127-h1", "prime127-h2", "prime127-h3", "prime127-h4", "prime257-isolated", "prime103-h3", "prime103-h4", *ARM_BLOBS, *TWO_POSITIVE_MODES, *FOUR_PARENT_LEAVES}:
        raise ValueError("unknown bounded check mode")
    if git(canonical, "rev-parse", "HEAD") != os.environ["BASE"]:
        raise ValueError("canonical base mismatch")
    if git(workspace / "formal", "rev-parse", "HEAD") != os.environ["FCPIN"]:
        raise ValueError("Formal Conjectures revision mismatch")
    catalog = json.loads((canonical / "data/catalog.json").read_text())
    if catalog["meta"]["upstreamCommit"] != os.environ["FCPIN"]:
        raise ValueError("canonical catalog pin mismatch")
    ancestors = []
    for path in sorted((canonical / "reductions").glob("*.lean")):
        name = path.relative_to(canonical).as_posix()
        blob = git(canonical, "hash-object", str(path))
        if blob != git(canonical, "rev-parse", "HEAD:" + name):
            raise ValueError("altered canonical prerequisite")
        ancestors.append({"path": name, "git_blob": blob})
    if len(ancestors) != 10:
        raise ValueError("wrong canonical prerequisite inventory")
    write_json(results / "ancestor-blobs.json", ancestors)
    boundary_plan = workspace / "work" / SOURCE_ROOT / "integration/final-assembly-input.json"
    if mode in {"compact", "compact-cuts", "ranked-cuts", "ranked-lifted", "ranked-divisors"} and boundary_plan.is_file():
        data = boundary_plan.read_bytes()
        verified = json.loads(data)
        write_json(results / "registered-boundary-context.json", {
            "scope": "Independent native zero-boundary provenance. The stock checker still reads just the unchanged candidate.",
            "assembly_plan_git_blob": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
            "matrix_source": verified["matrix_source"], "matrix_receipts": verified["matrix_receipts"],
            "total_original_boundaries": verified["total_original_boundaries"],
        })
    scripts = {}
    for name in ("batch_check.sh", "check.sh", "lint.py", "proof_checkout.py"):
        path = "tools/" + name
        scripts[path] = git(canonical, "rev-parse", "HEAD:" + path)
    if mode == "ranked-divisors":
        witness_path = workspace / "work" / SOURCE_ROOT / "compact-release/isolated-ranked/complete-divisors/stock-base.json"
        witness = json.loads(witness_path.read_text(encoding="utf-8"))
        if witness["canonical"] != os.environ["BASE"] or witness["catalog"] != git(canonical, "rev-parse", "HEAD:data/catalog.json"):
            raise ValueError("Canonical base or catalog differs from the finite43 input")
        if scripts != witness["checker_blobs"] or ancestors != sorted(witness["ancestor_blobs"], key=lambda ancestor: ancestor["path"]):
            raise ValueError("A canonical checker or finite43 ancestor differs from the verified input")
    write_json(results / "checker-blobs.json", scripts)
    (canonical / "statements").mkdir(exist_ok=True)
    git(canonical, "config", "user.name", "math-fleet Lean checker")
    git(canonical, "config", "user.email", "github-actions[bot]@users.noreply.github.com")
    generated = results / "reproduced-prime61.lean"
    if mode not in {"compact", "compact-cuts", "ranked-cuts", "ranked-lifted", "ranked-divisors", "finite47", "finite47-hints", "tail103", "tail103-split", "tail103-divisors", "outer61-deferred", "outer61-rows", "outer61-paged", "outer61-proper", "outer61-subset"}:
        generator = workspace / "work" / SOURCE_ROOT / "prime61"
        config = json.loads((generator / "render-input.json").read_text(encoding="utf-8"))
        receipt = json.loads((generator / "small-horizon/row-and-successor-checks.json").read_text(encoding="utf-8"))
        if len(config["rows"]) != len(receipt["rows"]):
            raise ValueError("incomplete local witness inventory")
        for entry, tightened in zip(config["rows"], receipt["rows"]):
            if entry["state"] != tightened["state"] or entry["witness"] != tightened["original_witness"]:
                raise ValueError("original prime61 state or witness mismatch")
            entry["witness"].update({k: tightened[k] for k in ("H", "scale", "rate", "costs")})
        prices = results / "reproduced-prime61-input.json"
        write_json(prices, config)
        subprocess.run([
            "node", str(generator / "render.mjs"),
            str(prices), str(generated)
        ], check=True)
    if mode in FOUR_PARENT_LEAVES:
        proof = workspace / "work" / SOURCE_ROOT / "publication/prime103-four" / (PRIME103 + ".json")
        raw = proof.read_bytes()
        receipt = json.loads(raw)
        if hashlib.sha256(raw).hexdigest() != "281b95ca1f14cc96782ac785c24e9aba16c2363b3f7d8d59fc5998a36d0a8923" or receipt["verdict"] != "accepted":
            raise ValueError("The four-hypothesis prime103 original stock verdict changed")
        (results / "prime103-parent-verdict.json").write_bytes(raw)
    if mode in FOUR_PARENT_LEAVES or mode in TWO_POSITIVE_MODES or mode in ARM_BLOBS or mode in {"prime103-h3", "prime103-h4", "prime383", "prime127-h1", "prime127-h2", "prime127-h3", "prime127-h4", "prime257-isolated"}:
        parent_receipt = generator / "verification/original-47654748999" / (THIRD + ".json")
        original_verdict = parent_receipt.read_bytes()
        if hashlib.sha256(original_verdict).hexdigest() != "bcbfffb758b304dcebc3d719fce68cd52d818d733c2e8e350816f0edb4f8f04c":
            raise ValueError("changed original stock verdict for the prime61 prerequisite")
        (results / "prime61-parent-verdict.json").write_bytes(original_verdict)
    inventory = []
    for repo, folder, name in selected_sources(workspace, mode):
        source_path = SOURCE_ROOT + "/" + folder + "/" + name
        if mode == "outer61-subset" and name.startswith("proofs/"):
            source_path = SOURCE_ROOT + "/" + folder + "/Subset61.lean"
        data = (repo / source_path).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        revision = git(repo, "rev-parse", "HEAD")
        if mode in FOUR_PARENT_LEAVES and name.startswith("proofs/"):
            if (blob, digest, len(data)) != TWO_POSITIVE_SOURCES[name]:
                raise ValueError("The prime103 positive child source changed")
        elif mode in TWO_POSITIVE_MODES and name in TWO_POSITIVE_SOURCES:
            if (blob, digest, len(data)) != TWO_POSITIVE_SOURCES[name]:
                raise ValueError("The checked two-hypothesis source or its complete child was altered: " + name)
        elif name in REDUCTION_BLOBS and blob != REDUCTION_BLOBS[name]:
            raise ValueError("The registered prerequisite differs from the finite product certificate: " + name)
        if len(data) > 524288:
            raise ValueError("oversized candidate")
        if mode == "ranked-divisors":
            if (blob, digest, len(data)) != (
                "3f2bf1dbeb90b767301da2a0567458dea05698b2",
                "3e1d2fbcdb2e4716396be2d477fe6c396968b6696b91e56c5b6e49a76a9d16b0", 514137,
            ):
                raise ValueError("The complete finite43 proper-divisor proof differs from the replayed source")
        if mode == "ranked-lifted":
            if (blob, digest, len(data)) != ("93e200dac86414822491dea5f1bcd6d437b43422", "5f3dc0034212049690fc77bd1260ac30e35c9ddeb4c794a9bb46e3964567e05f", 501908):
                raise ValueError("The isolated finite43 source differs from its 2231 lifted certificates")
        if mode == "ranked-cuts":
            if (blob, len(data)) != ("cff60c00c3e4c6f94f6e4c1741d335b64cdfb88a", 514243):
                raise ValueError("the complete finite43 source does not match its 2060 checked numerical groups")
        if mode == "compact":
            if (revision, blob, digest, len(data)) != (
                COMPACT_REVISION, COMPACT_BLOB, COMPACT_SHA256, 522161
            ):
                raise ValueError("the original complete candidate bytes differ")
        if mode == "compact-cuts":
            if (revision, blob, digest, len(data)) != (
                "2f9ddf02025632ae88b037231108ced2c38d934d", "91af555f12354e6797dc7145df192b7b32063546",
                "b5c74bfa121e7fc14c3277035c91a438cf54f4ca7317e90deff83124627a5ae8", 523819,
            ):
                raise ValueError("the 171 verified numeric packet groups differ from their source")
        if mode == "outer61-deferred" and name.startswith("proofs/"):
            if (blob, len(data)) != ("f76ac681edb162f3fbe580484b9351ffe41dd475", 163282):
                raise ValueError("The registered prime-61 witness differs from its corrected source")
        if mode == "outer61-proper":
            if name.startswith("reductions/") and blob != "a85f570615805b4f734d39b1c2969d3d8f81d114":
                raise ValueError("The signed immediate prime61 reduction differs")
            if name.startswith("proofs/") and (blob, digest, len(data)) != (
                "3d52673746c6b7f090c3af19fb293ac7bb968c2c",
                "b78183e1817d0943912cf2ad532e1005a85e429323ddac29ac1297a39d92bea4", 144048,
            ):
                raise ValueError("The independently reconstructed prime61 divisor proof differs")
        if mode == "outer61-subset" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != (
                "1018955de219b5e505dde4a9f782dcdc01ff3a71",
                "2b09476db38312d3d2919c0f444b5205c4c10165fa9211e4e1a46447f8440d52", 457494,
            ):
                raise ValueError("The registered subset-scanning candidate differs from its repaired source")
        if mode == "outer61-paged" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("6092b16879326a6df120e2dbe0f62380671afe56", "85c064d918e326ef6c19f0a4c62282d086440267ad3896b87d65fb69ae8c43bd", 452838):
                raise ValueError("The paged data or bounded-doubling prime61 proof differs")
        if mode == "outer61-rows" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ('c7ce4d029212f9cd7061ee53ef821992dcff780f', 'd3bcfb0820fb89acc1f6e491a080cf8fc150ae94988e4a9c659636d464f33a08', 429034):
                raise ValueError("The direct prime61 witness differs from its independently checked 2,943-state source")
        if mode == "prime103-h3" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("4a73a658df628620aaaba201ce181d2ffdf3906b", "a10dcf352100196652d5a25a4876594607300ec1e269361dc4cf34eba78100c0", 220333):
                raise ValueError("The complete prime103-to-113 witness differs")
        if mode == "prime103-h4" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("2a5977226a63a46c3f4114490a1268ae75007c00", "8930ccdbcaf493dae35afd529e06dd012358dbb2a97911c90fd38832c40e8e0b", 142973):
                raise ValueError("The complete prime103-to-191 witness differs")
        if mode == "prime127-h1" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("0bc3e342c9a31ea59f6449f170329578437966f8", "fe0e4c2a63e532bf1ebe47ad9e3aeeb88f6ee643fd91dee481cd52bd0a23f819", 523536):
                raise ValueError("The 2651 bounded prime383 groups differ from their source")
        if mode == "prime127-h2" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("8f2986bbabbaf4d705263c38862062ca091b7350", "d79edc35f326d3014717b38ac79405f5fdd18bc95e80bfd35efad04f59035cf2", 522424):
                raise ValueError("The 3483 bounded twelve-state checks differ from the exact prime191 certificate")
        if mode == "prime257-isolated" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("7763750253da0cb704521403e71e114c8b74fc1e", "8ad5768976fa2ed123dd0e6cf7bc50d80488adcaa1528ca5bd054fbe722e927a", 513190):
                raise ValueError("The 1886 isolated checks differ from the exact prime257 certificate")
        if mode == "prime127-h3" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("a5fb63d175a5f481671d64f29d08222b4b64a612", "0b05b79a1aa88c25b68529b42299788d8807ee8f8fd381e9bda7dd6a5ce1fca3", 509476):
                raise ValueError("The 8023-state witness for the registered prime257 child differs")
        if mode == "prime127-h4" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("a833864aa611cc9f44c1e353f682fb83a5add19d", "b613a6ba25bb626ef58a2fb9fe859e27fddae684596f89381120c0004b77b845", 181156):
                raise ValueError("The 1193-state witness for the registered prime281 child differs")
        if mode == "tail103-divisors" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("2b06be7326a43f174426466fb83cb4ffdac63c5c", "4ba125b6047ba5db590950df8ab70c9a761fac86b4bc57eabc79a58d3647ddfc", 97211):
                raise ValueError("The finite103 source differs from the twelve-state proper-divisor witness")
        if mode == "tail103-split" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != ("f5112b46e0bdca343f88638467795ab452d00648", "bcf61802b9970097c59dbd00fc18d18cd08043ae5c85369521c6e151f92e46b2", 98125):
                raise ValueError("The direct prime103 proof differs from its 281 exact exponent checks")
        if mode == "tail103" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != (
                "48d7cf017ed058f4b64a4d7bbc3fd4c6b4a76db1", "a774dcadad04c252cca47880f8f76ac0af09998f98ca3f32e80b4a4fd97107fe", 13050,
            ):
                raise ValueError("The isolated twelve-row prime103 witness differs from its pinned source")
        if mode == "finite47-hints" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != (
                "e41046acc43383deff7186a1ad755a504e1c9846",
                "c193721bd174234bfecfcbd82ca4facab0f5573c19f204324e6caa0e1d4229fd", 520125,
            ):
                raise ValueError("The direct registered forty-seven witness or its checked divisor hints changed")
        if mode == "finite47" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != (
                "753f1d4c1769da80f90be679dff6c87f8c133cd5",
                "57bc6fe34b7d02f2b189bc4ea370011fc2a1899f7a2542ef95f9bfa3546be5f1", 493302,
            ):
                raise ValueError("The full direct finite-47 source differs")
        if name == "reductions/" + THIRD + ".lean" and generated.read_bytes() != data:
            raise ValueError("prime61 renderer and submitted source differ")
        if mode == "prime383" and name.startswith("proofs/"):
            if (blob, digest, len(data)) != (
                "5a2dab65b18b08b61f19ec0727acfac472434e3e",
                "aa706ab1abf8fc23116f2ee7ee00d80019ad7d569241a25bfc6cf911eb1665b2", 493294,
            ):
                raise ValueError("Changed 152084-state prime383 source")
        if mode in ARM_BLOBS and name.startswith("proofs/"):
            child, expected_blob, expected_size = ARM_BLOBS[mode]
            if (name, blob, len(data)) != ("proofs/" + THIRD + "." + child + ".lean", expected_blob, expected_size):
                raise ValueError("The assembled prime61 witness differs from the pinned source")
        git(canonical, "sparse-checkout", "add", "/" + name)
        destination = canonical / name
        if destination.exists():
            raise ValueError("candidate already present before staging")
        destination.parent.mkdir(exist_ok=True)
        destination.write_bytes(data)
        parent = git(canonical, "rev-parse", "HEAD")
        lint = subprocess.run(
            ["python3", "-X", "utf8", "-I", "tools/lint.py", name, "data/catalog.json"],
            cwd=canonical, capture_output=True, text=True
        )
        (results / ("lint-" + destination.name + ".json")).write_text(lint.stdout)
        (results / ("lint-" + destination.name + ".stderr.txt")).write_text(lint.stderr)
        if lint.returncode:
            raise RuntimeError("canonical lint failed for " + name + "\n" + lint.stdout)
        git(canonical, "add", "--sparse", "--", name)
        git(canonical, "diff", "--cached", "--check")
        if git(canonical, "diff", "--cached", "--name-only").splitlines() != [name]:
            raise ValueError("unexpected candidate diff")
        git(canonical, "commit", "-qm", "Check the exact W406 " + mode + " candidate")
        revision_candidate = git(canonical, "rev-parse", "HEAD")
        (results / ("chain-" + str(len(inventory) + 1) + ".commit")).write_text(
            git(canonical, "cat-file", "commit", revision_candidate) + "\n"
        )
        inventory.append({
            "path": name, "git_blob": blob, "sha256": digest, "bytes": len(data),
            "source_repository": "tharunekam/math-work", "source_commit": revision,
            "source_path": source_path, "candidate_parent": parent,
            "candidate_commit": revision_candidate,
        })
    target = inventory[-1]
    (results / "candidate.commit").write_text(
        git(canonical, "cat-file", "commit", target["candidate_commit"]) + "\n"
    )
    (results / "candidate-parent.commit").write_text(
        git(canonical, "cat-file", "commit", target["candidate_parent"]) + "\n"
    )
    final_diff = git(canonical, "diff", "--name-status",
                     target["candidate_parent"], target["candidate_commit"])
    if final_diff != "A\t" + target["path"]:
        raise ValueError("the target commit is not an exact single added file")
    (results / "candidate-diff.txt").write_text(final_diff + "\n")
    git(canonical, "checkout", "--quiet", "--detach", target["candidate_parent"])
    if (canonical / target["path"]).exists():
        raise ValueError("target must be absent from the checked parent")
    if git(canonical, "status", "--porcelain"):
        raise ValueError("canonical parent has an unexpected worktree change")
    write_json(results / "source-blobs.json", inventory)
    write_json(results / "prepared.json", {
        "mode": mode, "canonical_base": os.environ["BASE"],
        "worker_commit": os.environ["GITHUB_SHA"],
        "target": target["path"], "candidate_commit": target["candidate_commit"],
        "candidate_parent": target["candidate_parent"],
        "candidate_tree": git(canonical, "rev-parse", target["candidate_commit"] + "^{tree}"),
        "parent_tree": git(canonical, "rev-parse", target["candidate_parent"] + "^{tree}"),
        "private_prerequisites": inventory[:-1],
        "context_label": "w406-private-" + mode,
        "public_submission_created": False,
    })


def trace_sandbox(pid, started, stream, scopes):
    """Collect process phases and cgroup limits without exposing raw command lines."""
    children = {}
    for stat in Path("/proc").glob("[0-9]*/stat"):
        try:
            line = stat.read_text()
            left, right = line.rsplit(")", 1)
            process_id = int(stat.parent.name)
            name = left.split("(", 1)[1]
            parent = int(right.split()[1])
            children.setdefault(parent, []).append((process_id, name))
        except (OSError, ValueError, IndexError):
            continue
    queue = [pid]
    records = []
    groups = {}
    while queue:
        current = queue.pop()
        for child, name in children.get(current, []):
            queue.append(child)
            if name not in {"bash", "bwrap", "cp", "lake", "lean", "systemd-run", "timeout"}:
                continue
            proc = Path("/proc") / str(child)
            try:
                cgroup = next(line[3:] for line in (proc / "cgroup").read_text().splitlines()
                              if line.startswith("0::"))
                args = (proc / "cmdline").read_bytes().split(b"\0")
                phase = None
                if name == "lean":
                    phase = ("submission" if any(b"OMASubmission_" in arg for arg in args) else
                             "staging" if any(b"oma_stage.lean" in arg for arg in args) else "dependency")
                elif name == "lake":
                    phase = "build" if b"build" in args else "environment"
                record = {"pid": child, "name": name, "phase": phase, "cgroup": cgroup}
                if phase == "dependency":
                    for arg in args:
                        filename = arg.rsplit(b"/", 1)[-1]
                        if re.fullmatch(rb"R_Erdos1052_erdos_1052(?:_[RH]\d+)+\.lean", filename):
                            record["canonical_reduction_module"] = filename[:-5].decode("ascii")
                            break
                records.append(record)
                scope = Path(cgroup).name
                if scope.startswith("run-") and scope.endswith(".scope"):
                    scopes.add(scope)
                if cgroup not in groups:
                    directory = Path("/sys/fs/cgroup") / cgroup.lstrip("/")
                    groups[cgroup] = {}
                    for key in ("memory.current", "memory.peak", "memory.max", "memory.events", "cpu.stat"):
                        source = directory / key
                        if source.is_file():
                            groups[cgroup][key] = source.read_text().strip()
            except (OSError, StopIteration):
                continue
    stream.write(json.dumps({"elapsed_seconds": round(time.monotonic()-started, 1),
                             "processes": records, "cgroups": groups}) + "\n")
    stream.flush()


def run_sandbox(command, cwd, env, results):
    scopes = set()
    started = time.monotonic()
    wall = datetime.now(timezone.utc).isoformat()
    with (results / "batch.stdout.txt").open("w") as out, \
            (results / "batch.stderr.txt").open("w") as err, \
            (results / "sandbox-resource-trace.jsonl").open("w") as trace:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err)
        while True:
            try:
                process.wait(timeout=15)
                break
            except subprocess.TimeoutExpired:
                try:
                    trace_sandbox(process.pid, started, trace, scopes)
                except OSError as failure:
                    trace.write(json.dumps({"observation_error": str(failure)}) + "\n")
    if scopes:
        arguments = ["journalctl", "--since", wall, "--no-pager", "-o", "short-iso-precise"]
        for scope in sorted(scopes):
            arguments.extend(["--unit", scope])
        try:
            journal = subprocess.run(arguments, capture_output=True, text=True, timeout=10)
            (results / "sandbox-scope-journal.txt").write_text(journal.stdout + journal.stderr)
        except (OSError, subprocess.TimeoutExpired):
            pass
    return process


def check(workspace, results=None, work_name="target"):
    results = workspace / "results" if results is None else results
    prepared = json.loads((results / "prepared.json").read_text())
    canonical = workspace / "canonical"
    batch = workspace / "batch"
    work = batch / work_name
    if git(canonical, "rev-parse", "HEAD") != prepared["candidate_parent"]:
        raise ValueError("checker worktree is not the exact candidate parent")
    env = dict(os.environ, WS=str(canonical), BC=str(batch),
               OMA_FC=str(workspace / "formal"), CHECK_MEM="6G")
    solo_after = os.environ.get("W406_SOLO_AFTER")
    if solo_after:
        prior_inputs = {
            ("47705939754", "ranked-cuts"): ("cff60c00c3e4c6f94f6e4c1741d335b64cdfb88a",
                "c3f61436a3ccef33beff9a6a3e9195c126e1bd7571fee827875a1f6042edc3ae", 514243),
            ("47678350275", "prime61-h1"): ("2b844722af6310adfc12e9bbd9c28647f8cae1ac",
                "83d948240ef5c371fe9710f2b918ff46ea882dc4c1a836f312200a1287dcc33f", 332108),
            ("47678350275", "prime61-h3"): ("a41096beb0039065e6c9b933557a5834ea8c64d3",
                "f09a79d87d8a9ed98057047eda41de4ffece664033e335efb1015bc7b13200c4", 329320),
        }
        expected = prior_inputs.get((solo_after, prepared["mode"]))
        if expected is None:
            raise ValueError("No original cgroup OOM receipt for this solo input")
        receipts = json.loads((results / "source-blobs.json").read_text())
        expected_parents = [] if solo_after == "47705939754" else [
            "a85f570615805b4f734d39b1c2969d3d8f81d114", "1ce2e027d15076584ddcfa6f388426afd6daffd3",
            "d7c48970484c78e99cf8bd3caf66fddbaaeb9721",
        ]
        if [entry["git_blob"] for entry in receipts[:-1]] != expected_parents:
            raise ValueError("the exact prerequisite chain differs from the original private stock check")
        literal = receipts[-1]
        if (literal["git_blob"], literal["sha256"], literal["bytes"]) != expected:
            raise ValueError("solo retry differs from the original 6G candidate")
        if prepared["canonical_base"] != "df67a5ede02453833c47bb740cfa87bceea0b407":
            raise ValueError("solo retry is not on the pinned canonical resource-policy commit")
        if git(canonical, "rev-parse", "HEAD:tools/batch_lib.sh") != "6cd2851e87fed70256c34d3c87d81e4dba11c6c6":
            raise ValueError("unexpected solo retry policy")
        env.pop("CHECK_MEM_ALONE", None)
        command_cap = ["bash", "-c", "source tools/batch_lib.sh && alone_mem"]
        solo_cap = subprocess.run(command_cap, cwd=canonical, env=env, check=True,
                                  capture_output=True, text=True).stdout.strip()
        if solo_cap != "13G":
            raise ValueError("canonical solo retry returned unexpected cap: " + solo_cap)
        write_json(results / "official-solo-policy.json", {
            "original_run": int(solo_after), "original_cap": env["CHECK_MEM"],
            "prior_systemd_result": "oom-kill", "canonical_commit": prepared["canonical_base"],
            "policy_command": command_cap, "solo_cap": solo_cap,
            "candidate_source": literal, "input_prerequisites": receipts[:-1],
        })
        env["CHECK_MEM"] = solo_cap
    command = [
        "bash", "tools/batch_check.sh", "commit", str(work),
        prepared["context_label"], prepared["candidate_commit"],
    ]
    write_json(results / "command.json", {
        "cwd": str(canonical), "argv": command,
        "env": {name: env[name] for name in ("WS", "BC", "OMA_FC", "ELAN_HOME", "CHECK_MEM")},
        "scope": "Unchanged canonical commit-mode sandbox with its ordinary per-file check limits.",
    })
    started = datetime.now(timezone.utc).isoformat()
    process = run_sandbox(command, canonical, env, results)
    for name in ("verdict.json", "sandbox.log", "lint.log", "lint.json", "diff.txt", "file"):
        path = work / name
        if path.exists():
            (results / name).write_bytes(path.read_bytes())
    for name in ("cap.ok", "cap.no"):
        if (batch / name).exists():
            (results / name).write_bytes((batch / name).read_bytes())
    verdict_path = results / "verdict.json"
    if not verdict_path.exists():
        write_json(verdict_path, {
            "verdict": "fault",
            "reason": "canonical batch process returned without a verdict",
        })
    verdict = json.loads(verdict_path.read_text())
    accepted = process.returncode == 0 and verdict.get("verdict") == "accepted"
    write_json(results / "outcomes.json", [{
        "file": prepared["target"], "exit": process.returncode,
        "started_at": started, "finished_at": datetime.now(timezone.utc).isoformat(),
        "verdict": verdict,
    }])
    (results / "check.exit").write_text("0\n" if accepted else "1\n")
    print(json.dumps({"target": prepared["target"], "process_exit": process.returncode,
                      "verdict": verdict.get("verdict"), "reason": verdict.get("reason")}), flush=True)
    raise SystemExit(0 if accepted else 1)


def check_reduction_then_leaf(workspace):
    """Preserve an independent stock verdict for the reduction before checking its first child."""
    results = workspace / "results"
    canonical = workspace / "canonical"
    inventory = json.loads((results / "source-blobs.json").read_text())
    leaf = json.loads((results / "prepared.json").read_text())
    parent = inventory[-2]
    name, reduction = ("prime103", PRIME103) if os.environ.get("MODE") == "prime103-h3" else ("prime127", PRIME127)
    if parent["path"] != "reductions/" + reduction + ".lean" or parent["candidate_commit"] != leaf["candidate_parent"]:
        raise ValueError("the candidate does not follow its exact reduction prerequisite")
    parent_results = results / name
    parent_results.mkdir(exist_ok=True)
    prepared = dict(leaf, mode=name, target=parent["path"],
                    candidate_commit=parent["candidate_commit"], candidate_parent=parent["candidate_parent"],
                    candidate_tree=git(canonical, "rev-parse", parent["candidate_commit"] + "^{tree}"),
                    parent_tree=git(canonical, "rev-parse", parent["candidate_parent"] + "^{tree}"),
                    private_prerequisites=inventory[:-2], context_label="w406-private-" + name)
    write_json(parent_results / "prepared.json", prepared)
    git(canonical, "checkout", "--quiet", "--detach", parent["candidate_parent"])
    try:
        check(workspace, parent_results, "target-" + name)
    except SystemExit as outcome:
        parent_exit = outcome.code
    finally:
        git(canonical, "checkout", "--quiet", "--detach", leaf["candidate_parent"])
    # The top-level receipt publisher preserves this subcheck even if the child fails later.
    write_json(results / (name + "-stock.json"), {
        path.name: path.read_text(encoding="utf-8") for path in parent_results.iterdir() if path.is_file()
    })
    parent_outcomes = json.loads((parent_results / "outcomes.json").read_text())
    if parent_exit:
        write_json(results / "outcomes.json", parent_outcomes)
        raise SystemExit(parent_exit)
    try:
        check(workspace)
    finally:
        target = results / "outcomes.json"
        child_outcomes = json.loads(target.read_text()) if target.is_file() else []
        write_json(target, parent_outcomes + child_outcomes)


def windows_receipt(workspace):
    results = workspace / "results"
    canonical = workspace / "canonical"
    prepared = json.loads((results / "prepared.json").read_text(encoding="utf-8"))
    if git(canonical, "rev-parse", "HEAD") != prepared["candidate_commit"]:
        raise ValueError("Windows checker ran outside the exact one-file commit")
    status = int((results / "stock.exit").read_text().strip())
    path = results / "verdict.json"
    verdict = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {
        "verdict": "fault", "reason": "original checker did not emit a verdict"}
    write_json(results / "outcomes.json", [{
        "file": prepared["target"], "exit": status, "verdict": verdict,
        "command": ["bash", "tools/check.sh", prepared["target"], path.as_posix()],
        "cwd": canonical.as_posix(), "env": {"OMA_FC": (workspace / "formal").as_posix()},
        "path_binding": "W100 checked Git Bash builtin pwd -W",
        "checker": "unchanged canonical tools/check.sh", "platform": "Windows",
    }])
    print(json.dumps(verdict, ensure_ascii=False), flush=True)
    raise SystemExit(0 if status == 0 and verdict.get("verdict") == "accepted" else 1)


def save(workspace):
    results = workspace / "results"
    files = {
        path.name: path.read_text(encoding="utf-8-sig")
        for path in results.iterdir()
        if path.is_file() and path.name != "cache.log"
    }
    original_builds = results / "original-imports/builds.json"
    if original_builds.is_file():
        files["original-imports/builds.json"] = original_builds.read_text(encoding="utf-8")
    mode = os.environ["MODE"]
    receipt = {
        "verified_at": datetime.now(timezone.utc).isoformat(),
        "worker_commit": os.environ["GITHUB_SHA"], "mode": mode,
        "platform": os.environ.get("RUNNER_OS"),
        "checker": "tools/check.sh" if os.environ.get("RUNNER_OS") == "Windows" else "tools/batch_check.sh",
        "base": os.environ["BASE"], "formal_conjectures": os.environ["FCPIN"],
        "mathlib": os.environ["MATHPIN"], "target": os.environ["PROOF"],
        "workflow_run": os.environ["GITHUB_RUN_ID"],
        "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "files": files,
    }
    data = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
    path = (SOURCE_ROOT + "/bounded/verification/" + os.environ["GITHUB_RUN_ID"] +
            "-" + os.environ["GITHUB_RUN_ATTEMPT"] + "-" + mode + ".json")
    endpoint = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/contents/" + path
    body = {
        "branch": "research/math-fleet/w406",
        "message": "Erdos1052: preserve " + receipt["checker"] + " " + mode + " checker evidence",
        "content": base64.b64encode(data).decode(),
    }
    for attempt in range(4):
        result = subprocess.run(
            ["gh", "api", "--method", "PUT", endpoint, "--input", "-"],
            input=json.dumps(body), text=True, capture_output=True
        )
        if result.returncode == 0:
            return
        existing = subprocess.run(
            ["gh", "api", endpoint + "?ref=research/math-fleet/w406"],
            capture_output=True, text=True
        )
        if existing.returncode == 0:
            stored = json.loads(existing.stdout)
            if base64.b64decode(stored.get("content", "")) == data:
                return
            raise RuntimeError("an existing receipt has different bytes")
        if attempt == 3:
            raise RuntimeError(result.stderr)
        time.sleep(2)


if __name__ == "__main__":
    action, workspace = sys.argv[1:]
    stock_check = check_reduction_then_leaf if os.environ.get("MODE") in {"prime383", "prime103-h3"} else check
    {"stage": stage, "check": stock_check, "save": save, "windows-receipt": windows_receipt}[action](Path(workspace).resolve())
