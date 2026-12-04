"""Extract every legacy Eligible = Yes record from the cited public Git snapshot."""
from collections import Counter
from pathlib import Path
import argparse
import json
import re
import subprocess

SHA = "f6ef7124a8569d2549c2614c6cf64e8da9b32d5e"
BASE = "https://github.com/TheJustinSunPrize/awards"
EXTRA = {
    "JSP-000448": [
        BASE + "/issues/569", BASE + "/pull/574", BASE + "/pull/4546#issuecomment-5840862550",
        BASE + "/pull/5632#issuecomment-7084851395",
        "https://github.com/google-deepmind/formal-conjectures/pull/6028#pullrequestreview-5482219694",
    ],
    "JSP-000609": [BASE + "/pull/4780", BASE + "/issues/233"],
    "JSP-001060": ["https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/docs/167.md"],
}


def links(field):
    return list(dict.fromkeys(re.findall(r'https?://[^\s)>"\]]+', field)))


def extract(clone):
    def read(path):
        return subprocess.check_output(["git", "-C", str(clone), "show", f"{SHA}:problems/{path}"], encoding="utf-8")

    volumes = {}
    result = []
    for line in read("README.md").splitlines():
        if not line.startswith("| JSP-"):
            continue
        key, problem, status, lean, eligible, solver_claim, lean_claim = (cell.strip() for cell in line[1:-1].split("|"))
        if eligible != "Yes":
            continue
        title, volume, anchor = re.fullmatch(r'\[(.+)\]\(([^#]+)#([^)]+)\)', problem).groups()
        assert key == anchor
        if volume not in volumes:
            volumes[volume] = {part.split('"', 1)[0]:part for part in read(volume).split('<a id="')[1:]}
        fields = dict(re.findall(r'^\| ([^|]+?) \| (.+?) \|$', volumes[volume][key], re.M))
        assert fields["Eligible to claim"] == eligible
        assert fields["Current status"].split("<br>", 1)[0] == status
        if lean.startswith("Reported"):
            classification = "standalone_source_missing_from_catalog_prior_submissions_found"
        elif "independent verification pending" in fields["Lean proof"]:
            classification = "reported_complete_independent_verification_pending"
        else:
            classification = "formalization_source_recorded"
        proof = links(fields["Lean proof"])
        assert proof or key == "JSP-000448"
        result.append(dict(id=key, title=title, catalog_url=f"{BASE}/blob/{SHA}/problems/{volume}#{key}",
                           status=status, lean_index=lean, eligible=eligible,
                           solver_claim=solver_claim, lean_claim=lean_claim, evidence_class=classification,
                           formalization_field_urls=proof, publication_field_urls=links(fields["Publication details"]),
                           attribution_field_urls=links(fields.get("Attribution basis", "")),
                           followup_sources=EXTRA.get(key, [])))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("awards_clone", type=Path)
    parser.add_argument("--out", type=Path, default=Path(__file__).with_name("eligible.json"))
    args = parser.parse_args()
    records = extract(args.awards_clone)
    report = dict(audit_date="2026-12-03", catalog_revision=SHA, total=len(records),
                  classifications=dict(Counter(r["evidence_class"] for r in records)),
                  solver_lean_claim_pairs=dict(Counter(f"{r['solver_claim']} / {r['lean_claim']}" for r in records)),
                  records=records)
    args.out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
