"""Calculate offline candidates for the single, specified proposal commit."""

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path

from reconstruct import check_known_records, commit_id, commit_payload


TREE = "02c0cfc83cc7a36e863f141f862ec27c2e1b13e2"
PARENT = "37eb90517bc40d91aab4112d53f71fa90b2eed4e"
MESSAGE = "Propose MO474969 factorial inequality with complete proof disclosed"


def parse_clock(value):
    result = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if result.utcoffset() is None:
        raise ValueError("A clock reading must include its UTC offset.")
    return result.astimezone(timezone.utc)


def candidates(dispatch, returned):
    if returned < dispatch:
        raise ValueError("Return time precedes dispatch time.")
    check_known_records()
    known = json.loads(Path(__file__).with_name("known-git-data.json").read_bytes())
    identities = {(record[role]["name"], record[role]["email"])
                  for record in known for role in ("author", "committer")}
    if len(identities) != 1:
        raise ValueError("Calibration records disagree on identity.")
    name, email = identities.pop()
    entries = []
    for stamp in range(int(dispatch.timestamp()), int(returned.timestamp()) + 2):
        utc = datetime.fromtimestamp(stamp, timezone.utc).isoformat().replace("+00:00", "Z")
        identity = {"name": name, "email": email, "date": utc}
        metadata = {"tree": {"sha": TREE}, "parents": [{"sha": PARENT}],
                    "author": identity, "committer": identity, "message": MESSAGE}
        entries.append({"utc": utc, "candidate_sha": commit_id(commit_payload(metadata, "-0600", "-0600"))})
    return {"source": "offline hash calculation only", "tree": TREE, "parent": PARENT,
            "message": MESSAGE, "dispatch_utc": dispatch.isoformat(), "return_utc": returned.isoformat(),
            "window": "floor(dispatch) through floor(return) + one second, both inclusive",
            "candidate_count": len(entries), "entries": entries}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dispatch", type=parse_clock)
    parser.add_argument("returned", type=parse_clock)
    args = parser.parse_args()
    print(json.dumps(candidates(args.dispatch, args.returned), indent=2))
