#!/usr/bin/env python3
"""Offline staging/evidence adapter for five fixed w03 helpers; no remote writes."""
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from datetime import datetime, timezone

REPOSITORY = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w03"
DIRECTORY = "research/math-fleet/workers/w03/verification"
REQUEST_PATH = DIRECTORY + "/request.json"
RUNNER_PATH = DIRECTORY + "/helper_runner.py"
WORKFLOW_PATH = ".github/workflows/math-fleet-helper-w03.yml"
SOURCE_DIRECTORY = "research/math-fleet/workers/w03/runs/20261130T035409Z/integrality"
HELPER_PATH = SOURCE_DIRECTORY + "/WeightedDivisorParity.lean"
GUARD_PATH = SOURCE_DIRECTORY + "/WeightedDivisorParityGuard.lean"
GUARD_SHA256 = "3bf37b9a83049d5a7d43f3681a87f4fc859a03c21906252ca19d0b28d93315d1"
GUARD_GIT_BLOB = "70700b51dd97bc520315944506a99c9f1d165ac3"
THEOREMS = ["A086811Review.weighted_divisor_pairing", "A086811Review.weighted_divisor_sum_even"]
GUARD_THEOREMS = ["MathFleetW03Guard.weighted_divisor_pairing", "MathFleetW03Guard.weighted_divisor_sum_even"]
# These are the only five supported statement contracts. Requests cannot add a
# profile, select a namespace, alter a guard, or supply an executable hook.
PROFILES = {
    HELPER_PATH: {
        "guard_path": GUARD_PATH, "guard_sha256": GUARD_SHA256, "guard_git_blob": GUARD_GIT_BLOB,
        "theorem_names": THEOREMS, "guard_theorems": GUARD_THEOREMS,
        "policy": "w03-weighted-divisor-helper-v1",
    },
    SOURCE_DIRECTORY + "/MissingOddPrime.lean": {
        "guard_path": SOURCE_DIRECTORY + "/MissingOddPrimeGuard.lean",
        "guard_sha256": "605bd1ec50263ebb579f1a6866cb128e01690dc0caa3e9840e73e30977ea7c38",
        "guard_git_blob": "2ed2dc5a8d25d3976956c0af8426615505a3bd0d",
        "theorem_names": ["A086811Review.sum_odd_primes_gt", "A086811Review.sum_distinct_prime_divisors_le",
                          "A086811Review.exists_odd_prime_not_dvd_parts"],
        "guard_theorems": ["MathFleetW03Guard.sum_odd_primes_gt", "MathFleetW03Guard.sum_distinct_prime_divisors_le",
                           "MathFleetW03Guard.exists_odd_prime_not_dvd_parts"],
        "policy": "w03-missing-odd-prime-helper-v1",
    },
    SOURCE_DIRECTORY + "/partition-contribution/PartitionContributionParity.lean": {
        "guard_path": SOURCE_DIRECTORY + "/partition-contribution/PartitionContributionParityGuard.lean",
        "guard_sha256": "c17c994d75a6262a13e035bd315cbbdbd9e019e205cc71285e0c164b6b6355b2",
        "guard_git_blob": "bb93ea6fe8fd6892658f058533d93438af362b44",
        "theorem_names": ["A086811Review.mobiusQuotient_mul_prime", "A086811Review.mobiusQuotient_eq_zero_of_sq_dvd",
                          "A086811Review.partition_contribution_weighted_sum_even"],
        "guard_theorems": ["MathFleetW03Guard.mobiusQuotient_mul_prime", "MathFleetW03Guard.mobiusQuotient_eq_zero_of_sq_dvd",
                           "MathFleetW03Guard.partition_contribution_weighted_sum_even"],
        "policy": "w03-partition-contribution-helper-v1",
    },
    SOURCE_DIRECTORY + "/finite-product/FiniteProductParity.lean": {
        "guard_path": SOURCE_DIRECTORY + "/finite-product/FiniteProductParityGuard.lean",
        "guard_sha256": "53ecb442c4d5e26d43fb25c51cc935700b4e69d270ab5f6d8425fecea122cab6",
        "guard_git_blob": "9e0e045c567c8251d384eaec37f3bbda835dd5c5",
        "theorem_names": ["A086811Review.coeff_prod_finite_monomial_sum",
                          "A086811Review.coeff_symmetrized_finite_product",
                          "A086811Review.symmetrizedContribution_filter_pos",
                          "A086811Review.indexed_partition_contribution_weighted_sum_even",
                          "A086811Review.finite_product_coefficient_weighted_sum_even",
                          "A086811Review.normalizedCyclotomicUnit_eq_moebius_product",
                          "A086811Review.normalizedCyclotomic_series_eq_moebius_product",
                          "A086811Review.normalizedCyclotomicUnit_coeff_eq",
                          "A086811Review.oneSubPowUnit_coe_of_pos"],
        "guard_theorems": ["MathFleetW03Guard.coeff_prod_finite_monomial_sum",
                           "MathFleetW03Guard.coeff_symmetrized_finite_product",
                           "MathFleetW03Guard.symmetrizedContribution_filter_pos",
                           "MathFleetW03Guard.indexed_partition_contribution_weighted_sum_even",
                           "MathFleetW03Guard.finite_product_coefficient_weighted_sum_even",
                           "MathFleetW03Guard.normalizedCyclotomicUnit_eq_moebius_product",
                           "MathFleetW03Guard.normalizedCyclotomic_series_eq_moebius_product",
                           "MathFleetW03Guard.normalizedCyclotomicUnit_coeff_eq",
                           "MathFleetW03Guard.oneSubPowUnit_coe_of_pos"],
        "policy": "w03-finite-product-cyclotomic-helper-v2",
    },
    SOURCE_DIRECTORY + "/general-integrality/GeneralIntegrality.lean": {
        "guard_path": SOURCE_DIRECTORY + "/general-integrality/GeneralIntegralityGuard.lean",
        "guard_sha256": "5c9d4c8df62039f01a6dbee07cbfb2f3ee20d25772cff5a3bcb39b17d83c80ed",
        "guard_git_blob": "f7cb1ba9c049c22ed6bb4d5ff63f722afdccd49e",
        "theorem_names": ["A086811Review.powerSeries_product_coefficients_eq",
                          "A086811Review.finite_monomial_factor_coeff",
                          "A086811Review.coeff_unit_inverse_eq_finite_geometric",
                          "A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor",
                          "A086811Review.normalizedCyclotomic_coeff_eq_finite_product",
                          "A086811Review.cyclotomic_coeff_eq_finite_product",
                          "A086811Review.cyclotomic_pair_coeff_eq_finite_products",
                          "A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover",
                          "A086811Review.cyclotomic_average_is_int_of_prime_cover"],
        "guard_theorems": ["MathFleetW03Guard.powerSeries_product_coefficients_eq",
                          "MathFleetW03Guard.finite_monomial_factor_coeff",
                          "MathFleetW03Guard.coeff_unit_inverse_eq_finite_geometric",
                          "MathFleetW03Guard.oneSubPowUnit_zpow_coeff_eq_finite_factor",
                          "MathFleetW03Guard.normalizedCyclotomic_coeff_eq_finite_product",
                          "MathFleetW03Guard.cyclotomic_coeff_eq_finite_product",
                          "MathFleetW03Guard.cyclotomic_pair_coeff_eq_finite_products",
                          "MathFleetW03Guard.cyclotomic_weighted_numerator_even_of_prime_cover",
                          "MathFleetW03Guard.cyclotomic_average_is_int_of_prime_cover"],
        "policy": "w03-general-integrality-helper-v1",
    },
}
PINS = {
    "formal_conjectures_repository": "google-deepmind/formal-conjectures",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
}
FC_MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PACKAGE_REVISIONS = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": PINS["mathlib_commit"],
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).absolute()
CONTROL, SOURCE, FC, OUT = (ROOT / p for p in ("control", "source", "fc", "helper-evidence"))
EXECUTABLE_PATHS = {RUNNER_PATH, WORKFLOW_PATH}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def no_duplicates(pairs):
    output = {}
    for key, value in pairs:
        require(key not in output, "duplicate JSON key: " + key)
        output[key] = value
    return output


def request_profile(d):
    require(d["helper_path"] in PROFILES, "helper path has no reviewed profile")
    profile = PROFILES[d["helper_path"]]
    require(all(d[key] == profile[key] for key in ("guard_path", "guard_sha256", "guard_git_blob", "theorem_names")),
            "helper/guard/theorem profile mismatch; independent runner review required")
    return profile


def guard_profile(guard):
    sha256, git_blob = digest(guard), blob_id(guard)
    matches = [p for p in PROFILES.values() if p["guard_sha256"] == sha256 and p["guard_git_blob"] == git_blob]
    require(len(matches) == 1, "original statement guard has no unique reviewed byte identity")
    return matches[0]


def validate_request(raw):
    require(len(raw) <= 8192, "request exceeds 8192 bytes")
    d = json.loads(raw, object_pairs_hook=no_duplicates)
    keys = set(PINS) | {"schema_version", "request_id", "purpose", "worker", "source_repository",
                        "source_commit", "helper_path", "helper_sha256", "helper_git_blob",
                        "guard_path", "guard_sha256", "guard_git_blob", "theorem_names"}
    require(isinstance(d, dict) and set(d) == keys, "unexpected or missing request fields")
    require(type(d["schema_version"]) is int and d["schema_version"] == 1, "unsupported schema")
    require(all(type(v) is str for k, v in d.items() if k not in {"schema_version", "theorem_names"}),
            "request scalar fields must be strings")
    require(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,79}", d["request_id"]), "invalid request_id")
    require(d["purpose"] == "helper_kernel_verification" and d["worker"] == "w03", "wrong helper purpose/owner")
    require(d["source_repository"] == REPOSITORY, "source repository is outside the permitted repository")
    for key in ("source_commit", "helper_git_blob", "guard_git_blob", "helper_sha256", "guard_sha256"):
        size = 64 if key.endswith("sha256") else 40
        require(re.fullmatch(r"[0-9a-f]{%d}" % size, d[key]), "invalid " + key)
    request_profile(d)
    for key, value in PINS.items():
        require(d[key] == value, "pin mismatch: " + key)
    return d


def verification_key(d):
    profile = request_profile(d)
    fields = {k: d[k] for k in (*PINS, "helper_path", "helper_sha256", "guard_path", "guard_sha256", "theorem_names")}
    fields.update(policy=profile["policy"], guard_theorems=profile["guard_theorems"],
                  fc_manifest_sha256=FC_MANIFEST_SHA256)
    return digest(json.dumps(fields, sort_keys=True, separators=(",", ":")).encode())


def write_json(name, value):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=no_duplicates)


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True).stdout


def head(repo, expected):
    require(git(repo, "rev-parse", "HEAD").decode().strip() == expected, "checkout mismatch: " + str(repo))


def request():
    return validate_request((OUT / "request.json").read_bytes())


def output(values):
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as file:
            for key, value in values.items():
                file.write(f"{key}={value}\n")


def validate_push(event, before, after, changed):
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong workflow repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_REF") == BRANCH,
            "only the w03 push workflow is supported")
    require(not event.get("forced") and not event.get("deleted"), "forced/deleted pushes are not requests")
    require(event.get("before") == before and event.get("after") == after,
            "push must contain exactly one new commit")
    require(all(p == WORKFLOW_PATH or p.startswith(DIRECTORY + "/") for p in changed),
            "request commit changes files outside the w03 verifier boundary")


def validate():
    OUT.mkdir(parents=True, exist_ok=True)
    raw = (CONTROL / REQUEST_PATH).read_bytes()
    d = validate_request(raw)
    (OUT / "request.json").write_bytes(raw)
    head(CONTROL, os.environ["GITHUB_SHA"])
    require(git(CONTROL, "show", "HEAD:" + REQUEST_PATH) == raw, "request working bytes differ from commit")
    parents = git(CONTROL, "rev-list", "--parents", "-n", "1", "HEAD").decode().split()
    require(len(parents) == 2, "verification request must be a single-parent commit")
    changed = set(git(CONTROL, "diff", "--name-only", "HEAD^1", "HEAD").decode().splitlines())
    validate_push(read_json(os.environ["GITHUB_EVENT_PATH"]), parents[1], os.environ["GITHUB_SHA"], changed)
    run = bool(changed & (EXECUTABLE_PATHS | {REQUEST_PATH}))
    write_json("validation.json", {"status": "validated" if run else "skipped_documentation_change",
                                   "request_sha256": digest(raw), "verification_key": verification_key(d),
                                   "changed_paths": sorted(changed)})
    output({"run": "1" if run else "0", "source_commit": d["source_commit"],
            "helper_path": d["helper_path"], "guard_path": d["guard_path"]})


def check_bytes(data, sha256, git_blob, mode="100644", tree_blob=None):
    require(mode == "100644", "source must be a regular, nonexecutable Git blob")
    require(digest(data) == sha256 and blob_id(data) == git_blob, "source SHA256 or Git blob mismatch")
    require(tree_blob is None or tree_blob == git_blob, "source Git tree blob mismatch")


def source_bytes(d, kind):
    path = d[kind + "_path"]
    tree = git(SOURCE, "ls-tree", "-z", "HEAD", "--", path).rstrip(b"\0").split(b"\t")
    require(len(tree) == 2 and tree[1].decode() == path, "missing exact source Git blob")
    mode, typ, sha = tree[0].decode().split()
    require(typ == "blob", "source is not a Git blob")
    data = git(SOURCE, "show", "HEAD:" + path)
    check_bytes(data, d[kind + "_sha256"], d[kind + "_git_blob"], mode, sha)
    return data


def lean_code(data):
    """Remove nested/line comments; this reviewed arithmetic lane needs no strings."""
    require(len(data) <= 524288, "helper or guard exceeds the bounded source size")
    text = data.decode("utf-8")
    result, index, depth = [], 0, 0
    while index < len(text):
        pair = text[index:index + 2]
        if pair == "/-":
            depth += 1
            result.append("  ")
            index += 2
        elif depth and pair == "-/":
            depth -= 1
            result.append("  ")
            index += 2
        elif depth:
            result.append("\n" if text[index] == "\n" else " ")
            index += 1
        elif pair == "--":
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
            result.append(" ")
        else:
            require(text[index] != '"', "string literals are outside this reviewed helper lane")
            result.append(text[index])
            index += 1
    require(depth == 0, "unterminated Lean comment")
    return "".join(result)


def preflight_sources(helper, guard):
    profile = guard_profile(guard)
    banned = {"sorry", "admit", "axiom", "constant", "opaque", "unsafe", "partial", "meta",
              "initialize", "builtin_initialize", "elab", "macro", "syntax", "declare_syntax_cat",
              "run_cmd", "run_tac", "native_decide", "native_eval", "implemented_by", "extern",
              "set_option", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
              "trace", "trace_state", "dbg_trace", "logInfo", "logWarning", "logError"}
    for name, data in (("helper", helper), ("guard", guard)):
        code = lean_code(data)
        tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code))
        require(not tokens & banned and "#" not in code, "unsupported executable/proof shortcut in " + name)
        require("MathFleetW03Guard" not in code, "reserved guard namespace in submitted source")
        imports = re.findall(r"(?m)^\s*import\s+([^\n]+)$", code)
        require(imports == ["Mathlib"] if name == "helper" else not imports, "helper imports must be exactly Mathlib; guard must have none")
    return profile


def compiled_bytes(helper, guard):
    profile = preflight_sources(helper, guard)
    positions = list(re.finditer(r"(?m)^example(?=\s)", guard.decode("utf-8")))
    require(len(positions) == len(profile["guard_theorems"]), "original statement example count differs from reviewed profile")
    text = guard.decode("utf-8")
    for position, theorem in reversed(list(zip(positions, profile["guard_theorems"]))):
        text = text[:position.start()] + "theorem " + theorem + text[position.end():]
    named = text.encode("utf-8")
    suffix = "".join("#print axioms " + theorem + "\n" for theorem in profile["theorem_names"] + profile["guard_theorems"]).encode()
    # Preserve the exact raw guard, then audit named copies of the same original types.
    return helper + b"\n" + guard + b"\n" + named + b"\n" + suffix, named


def check_fc_pins():
    head(FC, PINS["formal_conjectures_commit"])
    require((FC / "lean-toolchain").read_text().strip() == PINS["lean_toolchain"], "toolchain mismatch")
    raw = (FC / "lake-manifest.json").read_bytes()
    require(digest(raw) == FC_MANIFEST_SHA256, "full FC dependency manifest changed")
    manifest = json.loads(raw, object_pairs_hook=no_duplicates)
    require({p["name"]: p["rev"] for p in manifest["packages"]} == PACKAGE_REVISIONS,
            "dependency revision inventory changed")
    return manifest


def prepare():
    d = request()
    profile = request_profile(d)
    head(SOURCE, d["source_commit"])
    helper, guard = source_bytes(d, "helper"), source_bytes(d, "guard")
    compiled, named = compiled_bytes(helper, guard)
    check_fc_pins()
    for name, data in (("helper.lean", helper), ("guard.lean", guard), ("named-guard.lean", named),
                       ("compiled-helper.lean", compiled), ("fc-lake-manifest.json", (FC / "lake-manifest.json").read_bytes())):
        (OUT / name).write_bytes(data)
    write_json("provenance.json", {
        "scope": "worker_helper_kernel_verification", "artifact_kind": "helper", "request": d,
        "verification_key": verification_key(d), "fc_manifest_sha256": FC_MANIFEST_SHA256,
        "guard_theorems": profile["guard_theorems"], "helper_profile": profile["policy"],
        "compiled_sha256": digest(compiled), "named_guard_sha256": digest(named),
        "verifier_files_sha256": {p: digest((CONTROL / p).read_bytes()) for p in sorted(EXECUTABLE_PATHS)},
        "workflow_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "run_url": f"https://github.com/{REPOSITORY}/actions/runs/{os.environ.get('GITHUB_RUN_ID')}",
        "official_checker_used": False, "upstream_acceptance_observed": False,
    })


def environment():
    manifest = check_fc_pins()
    require(not git(FC, "status", "--porcelain", "--untracked-files=no"), "dirty FC before checking")
    packages = {}
    for item in manifest["packages"]:
        require(item["type"] == "git" and re.fullmatch(r"[A-Za-z0-9_]+", item["name"]), "unexpected dependency")
        package = FC / ".lake/packages" / item["name"]
        head(package, item["rev"])
        require(not git(package, "status", "--porcelain", "--untracked-files=no"), "dirty dependency: " + item["name"])
        packages[item["name"]] = item["rev"]
    elan = ROOT / ".elan/bin"
    require(Path(os.environ["ELAN_HOME"]) == ROOT / ".elan" and Path(os.environ["OMA_FC"]) == FC,
            "unexpected runtime location")
    versions = {p: subprocess.check_output([str(elan / p), "--version"], cwd=FC, text=True).strip()
                for p in ("elan", "lean", "lake")}
    require(re.search(r"\bversion 4\.33\.1(?:[, )])", versions["lean"]) and LEAN_COMMIT in versions["lean"],
            "actual Lean compiler does not match the reviewed release/commit")
    write_json("environment.json", {"versions": versions, "packages": packages,
                                    "fc_manifest_sha256": FC_MANIFEST_SHA256,
                                    "lean_num_threads": "1", "cache_hit": os.environ.get("CACHE_HIT") == "true",
                                    "elan_bootstrap_commit": "3cc76985a1becb3c03cd65c1c5007e6f186ae474"})


def compiler_environment():
    # No GitHub/Actions tokens or unrelated inherited variables are passed to Lean.
    names = {"HOME", "PATH", "LANG", "LC_ALL", "TMPDIR", "ELAN_HOME"}
    env = {key: value for key, value in os.environ.items() if key in names}
    env["LEAN_NUM_THREADS"] = "1"
    return env


def check():
    d = request()
    require(read_json(OUT / "validation.json")["status"] == "validated", "no executable request")
    read_json(OUT / "environment.json")
    helper, guard = (OUT / "helper.lean").read_bytes(), (OUT / "guard.lean").read_bytes()
    check_bytes(helper, d["helper_sha256"], d["helper_git_blob"])
    check_bytes(guard, d["guard_sha256"], d["guard_git_blob"])
    compiled, _ = compiled_bytes(helper, guard)
    require((OUT / "compiled-helper.lean").read_bytes() == compiled, "compiled helper bytes changed")
    filename = "MathFleetW03Helper_" + d["request_id"] + ".lean"
    destination = FC / filename
    with destination.open("xb") as file:
        file.write(compiled)
    argv = [str(ROOT / ".elan/bin/lake"), "env", "lean", filename]
    invocation = {"argv": argv, "cwd": str(FC), "compiled_sha256": digest(compiled),
                  "started_at": datetime.now(timezone.utc).isoformat(), "exit_code": None,
                  "timed_out": False, "lean_num_threads": "1", "credential_environment_forwarded": False}
    write_json("proof-invocation.json", invocation)
    with (OUT / "proof.log").open("wb") as log:
        child = subprocess.Popen(argv, cwd=FC, env=compiler_environment(), stdout=log,
                                 stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = child.wait(timeout=1800)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            code = 124
            invocation["timed_out"] = True
    invocation.update(exit_code=code, finished_at=datetime.now(timezone.utc).isoformat())
    write_json("proof-invocation.json", invocation)
    require(destination.read_bytes() == compiled, "actual compiler input changed during verification")
    return code


def axioms_from_log(log, theorem):
    pattern = re.escape("'" + theorem + "'") + r"(?: does not depend on any axioms| depends on axioms: \[(.*?)\])"
    reports = list(re.finditer(pattern, log, re.S))
    require(len(reports) == 1, "missing/duplicate axiom report: " + theorem)
    match = reports[0]
    require((match.start() == 0 or log[match.start() - 1] == "\n") and
            (match.end() == len(log) or log[match.end()] in "\r\n"), "axiom report is not a complete output line")
    axioms = sorted({a.strip() for a in (match[1] or "").replace("\n", " ").split(",") if a.strip()})
    require(set(axioms) <= ALLOWED_AXIOMS, "forbidden transitive axiom: " + theorem)
    return {"theorem": theorem, "axioms": axioms, "actual_report": match.group(0)}


def finalize():
    result = {"status": "fault", "scope": "worker_helper_kernel_verification", "artifact_kind": "helper",
              "related_catalog_target": "oeis-a086811", "catalog_target_completed": False,
              "integrality_conjunct_verified": False, "nonnegativity_verified": False,
              "official_checker_used": False, "upstream_acceptance_observed": False,
              "new_mathematical_result_claimed": False, "finished_at": datetime.now(timezone.utc).isoformat()}
    try:
        validation = read_json(OUT / "validation.json")
        result["verification_key"] = validation["verification_key"]
        if validation["status"] == "skipped_documentation_change":
            result.update(status="skipped_documentation_change", reason="no helper was compiled")
        else:
            require(validation["status"] == "validated", "no validated executable request")
            d = request()
            profile = request_profile(d)
            require(validation["verification_key"] == verification_key(d), "request verification identity changed")
            invocation = read_json(OUT / "proof-invocation.json")
            require(type(invocation["exit_code"]) is int and type(invocation["timed_out"]) is bool,
                    "compiler invocation did not finish with a typed result")
            expected_argv = [str(ROOT / ".elan/bin/lake"), "env", "lean", "MathFleetW03Helper_" + d["request_id"] + ".lean"]
            require(invocation["argv"] == expected_argv and invocation["cwd"] == str(FC) and
                    invocation["lean_num_threads"] == "1" and invocation["credential_environment_forwarded"] is False,
                    "compiler invocation differs from the fixed helper command")
            result["compiler_exit_code"] = invocation["exit_code"]
            if invocation["exit_code"] != 0 or invocation["timed_out"]:
                result.update(status="rejected", reason="compiler timeout" if invocation["timed_out"] else "helper does not compile")
            else:
                provenance = read_json(OUT / "provenance.json")
                require(provenance["request"] == d and provenance["verification_key"] == verification_key(d), "provenance changed")
                require(provenance["guard_theorems"] == profile["guard_theorems"], "provenance guard profile changed")
                environment_report = read_json(OUT / "environment.json")
                require(environment_report["packages"] == PACKAGE_REVISIONS and
                        environment_report["fc_manifest_sha256"] == FC_MANIFEST_SHA256, "environment report changed")
                require(re.search(r"\bversion 4\.33\.1(?:[, )])", environment_report["versions"]["lean"]) and
                        LEAN_COMMIT in environment_report["versions"]["lean"], "recorded compiler release/commit changed")
                check_fc_pins()
                head(SOURCE, d["source_commit"])
                helper, guard = source_bytes(d, "helper"), source_bytes(d, "guard")
                require((OUT / "helper.lean").read_bytes() == helper and (OUT / "guard.lean").read_bytes() == guard,
                        "evidence source/guard differs from exact Git bytes")
                compiled, named = compiled_bytes(helper, guard)
                require((OUT / "compiled-helper.lean").read_bytes() == compiled and
                        (OUT / "named-guard.lean").read_bytes() == named, "actual source or original-type guard mismatch")
                require(invocation["compiled_sha256"] == digest(compiled) == provenance["compiled_sha256"], "compiled digest changed")
                require((FC / ("MathFleetW03Helper_" + d["request_id"] + ".lean")).read_bytes() == compiled,
                        "actual compiler input changed")
                require(set(provenance["verifier_files_sha256"]) == EXECUTABLE_PATHS, "incomplete verifier identity record")
                for path, sha in provenance["verifier_files_sha256"].items():
                    require(path in EXECUTABLE_PATHS and digest((CONTROL / path).read_bytes()) == sha, "verifier changed during proof")
                log = (OUT / "proof.log").read_text(errors="replace")
                require(not re.search(r"(^|\n)[^\n]*:[0-9]+:[0-9]+: error", log), "compiler log contains an error")
                reports = [axioms_from_log(log, theorem) for theorem in profile["theorem_names"] + profile["guard_theorems"]]
                write_json("axioms.json", {"reports": reports})
                reason = ("exact helper and both original-type guards compiled; all four axiom reports allowed"
                          if len(reports) == 4 else
                          "exact helper and all three original-type guards compiled; all six axiom reports allowed"
                          if len(reports) == 6 else
                          "exact helper and all nine original-type guards compiled; all eighteen axiom reports allowed")
                result.update(status="kernel_checked", reason=reason,
                              guard_bytes_verified=True, source_theorems=profile["theorem_names"], guard_theorems=profile["guard_theorems"],
                              axioms=sorted(set().union(*(set(x["axioms"]) for x in reports))))
    except Exception as error:
        result.update(status="fault", reason=str(error))
        if (OUT / "adapter-error.json").exists():
            result["adapter_error"] = read_json(OUT / "adapter-error.json")
    write_json("result.json", result)
    entries = [f"{digest(path.read_bytes())}  {path.relative_to(OUT)}" for path in sorted(OUT.rglob("*"))
               if path.is_file() and path.name != "SHA256SUMS"]
    (OUT / "SHA256SUMS").write_text("\n".join(entries) + "\n")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as file:
            file.write("## w03 helper verification\n\n```json\n" + json.dumps(result, indent=2) + "\n```\n")


def main():
    command = sys.argv[1]
    try:
        if command == "gate":
            return 0 if read_json(OUT / "result.json")["status"] in {"kernel_checked", "skipped_documentation_change"} else 1
        phases = {"validate": validate, "prepare": prepare, "environment": environment, "check": check, "finalize": finalize}
        return phases[command]() or 0
    except Exception as error:
        write_json("adapter-error.json", {"phase": command, "error": str(error)})
        print(f"{command}: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
