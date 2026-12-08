"""Apply the verified proof-length correction to the existing author PR."""
from pathlib import Path
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
M = json.loads((HERE / "metadata.json").read_text(encoding="utf-8"))
ENDPOINT = f"repos/{M['repository']}/pulls/{M['pr']}"


def blob(text):
    raw = text.encode()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read():
    return json.loads(subprocess.check_output(["gh", "api", ENDPOINT]))


def main():
    proposed = (HERE / "description.md").read_text(encoding="utf-8")
    if blob(proposed) != M["after_body_blob"]:
        raise ValueError("Prepared body differs from its verified Git blob.")
    before = read()
    if before["state"] != "open":
        print(json.dumps({"state": before["state"], "merged": before["merged"]}))
        return
    if before["body"] == proposed:
        print("Existing description verified.")
        return
    if (before["user"]["login"] != M["author"] or before["base"]["ref"] != "main"
            or before["base"]["repo"]["full_name"] != M["repository"]
            or before["head"]["sha"] not in (M["original_head"], M["repaired_head"])
            or blob(before["body"] or "") != M["before_body_blob"]):
        raise ValueError("Author, base, head or original description changed.")
    fresh = read()
    if (fresh["state"], fresh["head"]["sha"], fresh["body"]) != (
            "open", before["head"]["sha"], before["body"]):
        raise ValueError("The PR changed during the final read.")
    response = subprocess.run(["gh", "api", "--method", "PATCH", ENDPOINT, "--input", "-"],
                              input=json.dumps({"body": proposed}).encode(), stdout=subprocess.DEVNULL)
    result = read()
    if result["body"] != proposed:
        raise RuntimeError(f"PATCH exit {response.returncode}; prepared body is absent after readback")
    print(json.dumps({"pr": M["pr"], "head": result["head"]["sha"], "body_blob": blob(result["body"]),
                      "url": result["html_url"], "state": result["state"]}))


if __name__ == "__main__":
    main()
