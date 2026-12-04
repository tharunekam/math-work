"""Check q2552 signature cases and independently replay the sixteen proof archives."""
import hashlib
from itertools import product
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_q3443 as common

SOURCE_RUN = 47403456556
SOURCE_HEAD = "c1041fa0fe97bf61640454b5a10faeb07c5a4725"
SOURCE_ARTIFACT = "a214294-q3443-" + SOURCE_HEAD + "-1"
CASES = [f"p{i}{j}" for i, j in product(range(4), repeat=2)]
CHECKER_HASH = "85148216448a5364afb1f22bdd297cf3298874fe4aa8476568bd3012bd586071"


def hashes():
    audit = HERE.parent / "audit/side33-coverage-replay.json"
    rows = json.loads(audit.read_text())["q2552"]["split_records"]
    found = {r["case_id"]: r["cnf_sha256"] for r in rows}
    assert len(rows) == 16 and list(sorted(found)) == CASES
    return found


def verify_sat(cnf, geometry, fixed, log, destination):
    tiles, hole_vars, quadrants, cross = geometry
    model = {int(x) for line in log.read_text().splitlines() if line.startswith("v ")
             for x in line[2:].split() if int(x)}
    with cnf.open() as src:
        _, _, nv, nc = src.readline().split()
        assert {abs(x) for x in model} == set(range(1, int(nv) + 1))
        assert len(model) == int(nv)
        count = 0
        for line in src:
            literals = list(map(int, line.split()))
            assert literals[-1] == 0 and any(x in model for x in literals[:-1])
            count += 1
        assert count == int(nc)
    chosen = [t for i, t in enumerate(tiles, 1) if i in model]
    used = set()
    board = set(product(range(33), repeat=2))
    for r, c, v, h in chosen:
        assert 0 <= r <= 30 and 0 <= c <= 30 and v in (0, 2) and h in (0, 2)
        shape = {(r + v, c + k) for k in range(3)} | {(r + k, c + h) for k in range(3)}
        assert len(shape) == 5 and shape <= board and shape.isdisjoint(used)
        used.update(shape)
    holes = board - used
    assert holes == {pt for pt, var in hole_vars.items() if var in model}
    assert len(holes) <= 14 and holes.isdisjoint(cross)
    assert all(len(holes & q) <= cap for q, cap in zip(quadrants, [2, 5, 5, 2]))
    assert holes & (quadrants[0] | quadrants[3]) == fixed
    common.save(destination, {"cnf_sha256": common.digest(cnf), "placements": chosen,
                              "uncovered": sorted(holes), "signature": sorted(fixed)})
    return {"tiles": len(chosen), "holes": len(holes), "witness_sha256": common.digest(destination)}


def run_case(case):
    if case not in CASES[1:]:
        raise ValueError("p00 is supplied by its existing run")
    common.OUT.mkdir(exist_ok=True)
    common.prepare()
    import mincap7
    import split_mincap7
    import trim
    assert common.digest(Path(trim.__file__)) == json.loads((common.OUT / "input-receipt.json").read_text())["trimmer_sha256"]
    assert common.digest(common.CHECKER / "check_lrat.mjs") == CHECKER_HASH
    i, j = map(int, case[1:])
    _, tiles, hole_vars, quadrants, cross = mincap7.build(2)
    cnf, fixed = split_mincap7.build(i, j)
    assert cnf.stem == case and common.digest(cnf) == hashes()[case]
    result = common.OUT / (case + ".result.json")
    try:
        common.solve(cnf, 330700 + 4 * i + j, 180)
    except ValueError as exc:
        state = json.loads(result.read_text())
        if str(exc) != "positive control unexpectedly returned SAT" or state.get("solver_exit") != 10:
            raise
        witness = verify_sat(cnf, (tiles, hole_vars, quadrants, cross), fixed,
                             common.OUT / (case + ".solver.log"), common.OUT / (case + ".witness.json"))
        state.pop("verification_error", None)
        state.update(status="CHECKED_PHYSICAL_WITNESS", **witness)
        common.save(result, state)
    finally:
        if result.exists():
            state = json.loads(result.read_text())
            state.update(case_id=case, quadrant_budgets=[2, 5, 5, 2], fixed_signature=sorted(fixed),
                         workflow_run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                         runner_commit=os.environ["GITHUB_SHA"], checker_sha256=CHECKER_HASH)
            common.save(result, state)


def read_api(path):
    return json.loads(subprocess.check_output(["gh", "api", path]))


def prior_control(destination):
    repo = "repos/tharunekam/math-work/actions/"
    run = read_api(repo + f"runs/{SOURCE_RUN}")
    assert run["head_sha"] == SOURCE_HEAD and run["path"] == ".github/workflows/a214294-q3443.yml"
    for _ in range(50):
        records = read_api(repo + f"runs/{SOURCE_RUN}/artifacts?per_page=100")["artifacts"]
        matching = [row for row in records if row["name"] == SOURCE_ARTIFACT and not row["expired"]]
        if matching:
            break
        run = read_api(repo + f"runs/{SOURCE_RUN}")
        if run["status"] == "completed":
            raise ValueError("original p00 artifact unavailable")
        time.sleep(15)
    else:
        raise TimeoutError("original p00 artifact has not been uploaded")
    artifact, = matching
    path = destination / "prior.zip"
    with path.open("wb") as dst:
        subprocess.run(["gh", "api", repo + f'artifacts/{artifact["id"]}/zip'], stdout=dst, check=True)
    actual = "sha256:" + common.digest(path)
    assert artifact["digest"] == actual
    with zipfile.ZipFile(path) as z:
        for name in ["input-receipt.json", "p00.result.json", "p00.cnf.xz", "p00.trim.lrat.xz"]:
            with z.open(name) as src, (destination / name).open("wb") as dst:
                shutil.copyfileobj(src, dst)
    path.unlink()
    return {"run_id": SOURCE_RUN, "head": SOURCE_HEAD, "attempt": 1,
            "artifact_id": artifact["id"], "artifact_digest": actual, "artifact_name": SOURCE_ARTIFACT}


def replay(case, folder, expected, source, checker, ledger):
    result = json.loads((folder / f"{case}.result.json").read_text())
    assert result["cnf_sha256"] == expected
    inputs = json.loads((folder / "input-receipt.json").read_text())
    assert inputs["runner_commit"] == source["head"] and inputs["checker_sha256"] == CHECKER_HASH
    assert inputs["source_commit"] == "baff14066af3401d231f9ac785a589d1e6b4abf1"
    if case != "p00":
        assert result["case_id"] == case and result["runner_commit"] == source["head"]
        assert str(result["workflow_run"]) == str(source["run_id"])
        assert str(result["attempt"]) == str(source["attempt"])
    row = {"case_id": case, "source": source, "cnf_sha256": expected, "status": result["status"],
           "case_result_sha256": common.digest(folder / f"{case}.result.json"), "replayed_empty": False}
    ledger.append(row)
    if result["status"] != "CHECKED_BRANCH_UNSAT":
        return
    assert result["solver_exit"] == 20 and result["checker"]["empty"] is True
    with tempfile.TemporaryDirectory() as tmp:
        cnf, proof = Path(tmp) / "input.cnf", Path(tmp) / "trace.lrat"
        for target, archive in [(cnf, folder / (case + ".cnf.xz")), (proof, folder / (case + ".trim.lrat.xz"))]:
            with lzma.open(archive, "rb") as src, target.open("wb") as dst:
                shutil.copyfileobj(src, dst)
        assert common.digest(cnf) == expected and common.digest(proof) == result["proof_sha256"]
        assert common.digest(folder / (case + ".trim.lrat.xz")) == result["compressed_proof_sha256"]
        output = subprocess.run(["node", "--max-old-space-size=4096", str(checker), str(cnf), str(proof)],
                                capture_output=True, text=True, check=True, timeout=360)
        checked = json.loads(output.stdout)
        assert checked["empty"] is True and checked["derived"] > 0
        assert checked["inputClauses"] == result["checker"]["inputClauses"]
        row.update(replayed_empty=True, input_clauses=checked["inputClauses"], derived=checked["derived"],
                   proof_sha256=result["proof_sha256"], compressed_proof_sha256=result["compressed_proof_sha256"])


def aggregate():
    dest = Path("coverage")
    dest.mkdir(exist_ok=True)
    prior = Path("prior")
    prior.mkdir(exist_ok=True)
    checker = common.CHECKER / "check_lrat.mjs"
    assert common.digest(checker) == CHECKER_HASH
    expected = hashes()
    table = {"scope": "the sixteen frozen q2552 two-hole signature formulas", "root_proved": False,
             "unrestricted_side33_excluded": False, "checked_all_16": False,
             "checker_sha256": CHECKER_HASH, "audit_sha256": common.digest(HERE.parent / "audit/side33-coverage-replay.json"),
             "cases": [], "errors": {}, "prior_source_run": SOURCE_RUN, "matrix_source_run": os.environ["GITHUB_RUN_ID"]}
    try:
        current = read_api("repos/tharunekam/math-work/actions/runs/" + os.environ["GITHUB_RUN_ID"] + "/artifacts?per_page=100")
        catalog = {a["name"]: a for a in current["artifacts"] if not a["expired"]}
    except Exception as error:
        catalog = {}
        table["errors"]["matrix_artifact_inventory"] = repr(error)
    for case in CASES:
        try:
            if case == "p00":
                source, folder = prior_control(prior), prior
            else:
                attempt = os.environ["GITHUB_RUN_ATTEMPT"]
                run = os.environ["GITHUB_RUN_ID"]
                name = f"q2552-case-{case}-{run}-{attempt}"
                artifact = catalog[name]
                source = {"run_id": run, "head": os.environ["GITHUB_SHA"], "attempt": attempt, "artifact_name": name,
                          "artifact_id": artifact["id"], "artifact_digest": artifact["digest"]}
                folder = Path("packets") / name
            replay(case, folder, expected[case], source, checker, table["cases"])
        except Exception as error:
            table["errors"][case] = repr(error)
        finally:
            verified = {r["case_id"] for r in table["cases"] if r["replayed_empty"]}
            table.update(verified_count=len(verified), outstanding=sorted(set(CASES) - verified),
                         checked_all_16=(verified == set(CASES) and not table["errors"]))
            common.save(dest / "q2552-coverage.json", table)
    print(json.dumps({"checked_all_16": table["checked_all_16"], "outstanding": table["outstanding"]}))
    if not table["checked_all_16"]:
        raise SystemExit(1)


if __name__ == "__main__":
    if sys.argv[1:] == ["aggregate"]:
        aggregate()
    elif len(sys.argv) == 3 and sys.argv[1] == "case":
        run_case(sys.argv[2])
    else:
        raise SystemExit("use case pIJ or aggregate")
