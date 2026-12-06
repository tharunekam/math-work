"""Recheck the reduced integer certificates and prove all listed 90-site cases."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import sys

from check_full22 import configure, load_base, NAMESPACE, BASE_RUN, BASE_SOURCE
from check_domains import render_group
from replay_duals import verify
from assemble import render as assemble
from render import geometry

HERE = Path(__file__).resolve().parent


def run(output, executable):
    stock, version = configure(executable)
    output.mkdir(parents=True, exist_ok=True)
    build, base, artifact = load_base(output, version)
    reduced = json.loads((HERE / "small-weights21.json").read_bytes())
    roots = (HERE / "small-weights21.jsonl").read_bytes()
    assert hashlib.sha256(roots).hexdigest() == reduced["sha256"]
    records = [json.loads(line) for line in roots.splitlines()]
    plan = json.loads((HERE / "small-domains21.json").read_bytes())
    assigned = (HERE / "small-domains21.tsv").read_bytes()
    assert hashlib.sha256(assigned).hexdigest() == plan["assignment_sha256"]
    pairs = [tuple(map(int, line.split())) for line in assigned.splitlines()]
    assert len(records) == plan["templates"] == 1011
    masks = [w for w, _ in pairs]
    assert masks == sorted(set(masks)) and len(masks) == plan["profiles"] == 5247
    memberships = [[] for _ in records]
    for word, index in pairs:
        assert 0 <= index < len(records)
        memberships[index].append(word)
    checked = verify(([w, records[i][1]] for w, i in pairs), population=21)
    expected = plan["independent_integer_replay"]
    assert all(checked[k] == expected[k] for k in ("profiles", "nodes", "leaves"))
    assert checked["weighted_rows"] == expected["weightedRows"]
    assert checked["denominators"] == {int(k): v for k,v in expected["denominators"].items()}
    rows = geometry()
    ids = {tuple(row): label for row, label in base["identifiers"]}
    groups = []
    order = []
    used = [i for i, words in enumerate(memberships) if words]
    for offset in range(0, len(used), 16):
        indices = used[offset:offset+16]
        name = f"SmallDomain21Group{offset//16:03}"
        render_group(indices, records, memberships, rows, ids, base["pages"], build, name)
        groups.append(name)
        for i in indices:
            order.extend(memberships[i])
    assert sorted(order) == masks
    def compile_module(name):
        stock.kernel(build, name)
        print(json.dumps({"accepted": name, "exit_status": 0}), flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, groups))
    root = "SmallDomain21Catalogue"
    assemble(groups, build, root, order)
    compile_module(root)
    audit = stock.audit(build, "AuditSmallDomain21", [
        (root, NAMESPACE + root + "." + name) for name in ("aligned", "family", "upper")])
    result = {"worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
              "compiler": version, "base_run": BASE_RUN, "base_source": BASE_SOURCE,
              "base_artifact": artifact["id"], "assignment_sha256": plan["assignment_sha256"],
              "checked_templates": len(used), "numeric": checked, "axioms": audit,
              "exit_status": 0, "complete_population21": False}
    (build / "small-domain21-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:3]))
