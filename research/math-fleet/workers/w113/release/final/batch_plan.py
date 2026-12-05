"""Plan the original W113 tree for the actual upstream [batch] checks.

Upstream checks all reductions against the base in parallel, then makes
accepted reductions visible to proofs. Descendant reductions therefore
belong to a later batch after their ancestor reaches upstream main.
"""
import hashlib
import json
import re
from pathlib import Path

LIMIT = 200


def prerequisite(path):
    target = Path(path).stem
    if path.startswith("reductions/"):
        target = re.sub(r"\.R[1-9][0-9]*$", "", target)
    parent = re.fullmatch(r"(.+\.R[1-9][0-9]*)\.H[1-9][0-9]*", target)
    if not parent:
        raise ValueError(f"unrecognized step {path}")
    return "reductions/" + parent[1] + ".lean"


def make_plan(files, already, root, limit=LIMIT):
    if not 1 <= limit <= LIMIT:
        raise ValueError("upstream file cap")
    done = set(already)
    if not done <= files.keys():
        raise ValueError("unrecognized existing target")
    outside = prerequisite("proofs/" + root + ".lean")
    owners = {}
    plan = []
    while remaining := sorted(files.keys() - done):
        ready = lambda t: prerequisite(t) in done or prerequisite(t) == outside
        reductions = [t for t in remaining if t.startswith("reductions/") and ready(t)]
        proofs = [t for t in remaining if t.startswith("proofs/")]
        selected = reductions[:limit]
        accepted = set(selected)
        available_proofs = [t for t in proofs if ready(t) or prerequisite(t) in accepted]
        selected.extend(available_proofs[:limit-len(selected)])
        if not selected:
            raise ValueError("cycle or missing parent for " + remaining[0])
        identifier = f"part-{len(plan)+1:03d}"
        external = sorted({prerequisite(t) for t in selected} - set(selected))
        parents = sorted({owners[p] for p in external if p in owners})
        digest = hashlib.sha256(json.dumps([(t,files[t]) for t in selected],
                                           separators=(",",":")).encode()).hexdigest()
        plan.append({"id":identifier,"paths":selected,"requires_paths":external,
                     "after":parents,"branch":f"batch/erdos128-vega13-light-{identifier}-{digest[:12]}"})
        done.update(selected)
        owners.update(dict.fromkeys(selected,identifier))
    return plan


def write_packets(out, plan, root, run, base, receipts):
    out=Path(out)
    (out/"batch-plan.json").write_text(json.dumps({"file_limit":LIMIT,"target":root,"checked_base":base,
        "receipt_run":run,"batches":plan},indent=2)+"\n")
    for part in plan:
        dest=out/"batches"/part["id"]
        dest.mkdir(parents=True,exist_ok=True)
        paths=part["paths"]
        title=f"[batch] Weighted Vega13 pentagon-light proof, {part['id']} of {len(plan)}"
        (dest/"PR-title.txt").write_text(title+"\n")
        body=(f"Agent: Codex\nModel: GPT-6\n\nThis batch contributes {len(paths)} of the verified reductions and proofs for "
              f"the registered Erdős 128 step `{root}`. Every listed source passed the unchanged "
              f"upstream checker. The integrated Lean theorem closes the full pentagon-light step.\n\n"
              f"[Integrated theorem and original checker receipts](https://github.com/tharunekam/math-work/actions/runs/{run})\n\n"
              "| File | Verified SHA-256 |\n|---|---|\n")
        for path in paths:
            digest=receipts[path]["sha256"]
            if not re.fullmatch(r"[0-9a-f]{64}",digest):
                raise ValueError("invalid verified source digest for "+path)
            body+=f"| `{path}` | `{digest}` |\n"
        if len(body)>65536:
            raise ValueError("the upstream pull request body exceeds GitHub's maximum length")
        (dest/"PR-body.md").write_text(body)
        (dest/"files.json").write_text(json.dumps({t:receipts[t] for t in paths},indent=2)+"\n")
