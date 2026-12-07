"""Advance the frozen world-172 search and publish every mathematical batch with a blob guard."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zlib

REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/w102"
AREA = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/"
STATE_PATH = AREA + "hosted-fourth-172/state.json"
BACKEND = AREA + "advance-hosted-world172.mjs"
PLAN = "3cd24e68af5a154384562e4d0cafe1818bc83b56114aa3c804206488a2f2c27b"

def api(method, endpoint, token, data=None):
    payload = None if data is None else json.dumps(data).encode()
    req = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + endpoint, data=payload,
        method=method, headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                               "Content-Type": "application/json", "User-Agent": "W102-world172-mathematics"})
    with urllib.request.urlopen(req, timeout=45) as result:
        return json.load(result)

def read_state(token):
    try:
        record = api("GET", "/contents/" + STATE_PATH + "?ref=" + urllib.parse.quote(BRANCH,safe=""), token)
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None, None
        raise
    if record.get("encoding") == "base64":
        raw = base64.b64decode(record["content"])
    else:
        blob = api("GET", "/git/blobs/" + record["sha"], token)
        raw = base64.b64decode(blob["content"])
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == record["sha"]
    wrapper = json.loads(raw)
    state = zlib.decompress(base64.b64decode(wrapper["state_zlib_base64"],validate=True))
    assert hashlib.sha256(state).hexdigest() == wrapper["state_sha256"]
    return record["sha"], state

def publish(token, old_blob, envelope, message):
    payload = {"branch": BRANCH, "message": message, "content":base64.b64encode(envelope).decode()}
    if old_blob:
        payload["sha"] = old_blob
    expected_blob = hashlib.sha1(b"blob " + str(len(envelope)).encode() + b"\0" + envelope).hexdigest()
    for attempt in range(6):
        try:
            obj = api("PUT", "/contents/" + STATE_PATH, token, payload)
            assert obj["content"]["sha"] == expected_blob
            return expected_blob
        except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError) as error:
            if isinstance(error, urllib.error.HTTPError) and error.code not in (409,422,500,502,503,504):
                raise
            current, _ = read_state(token)
            if current == expected_blob:
                return expected_blob
            if current != old_blob:
                raise RuntimeError("The published scientific checkpoint changed. Refusing overlap.") from error
            if attempt == 5:
                raise
            time.sleep(min(12,2**attempt))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    args = parser.parse_args()
    settings = json.loads(args.request.read_bytes())
    assert settings["world"] == 172 and settings["plan_sha256"] == PLAN
    assert settings["source_commit"] == subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()
    assert settings["previous_blob"] is None or (len(settings["previous_blob"])==40 and
             all(c in "0123456789abcdef" for c in settings["previous_blob"]))
    assert os.environ["GITHUB_REPOSITORY"] == REPOSITORY and os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH
    token = os.environ.pop("W102_CHECKPOINT_TOKEN")
    blob, saved = read_state(token)
    if blob != settings["previous_blob"]:
        print("The request has already advanced or has been superseded by a different checkpoint.",flush=True)
        return
    node_env = os.environ.copy()
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="w102-172-") as work:
        work = Path(work)
        local, advanced = work / "prior.json", work / "advanced.json"
        if saved:
            local.write_bytes(saved)
        # Decode the public, checksum-pinned signed bank once for this runner.
        native_path = Path(AREA.split("short-domain/")[0]) / "template-bank/joint-independent/global-cap/unique-native-gluing/forest-native"
        subprocess.run(["python3",str(native_path/"decode-native-59984.py"),str(native_path/"native-59984-physical.json"),str(work/"rows.bin")],check=True,env=node_env)
        assert hashlib.sha256((work/"rows.bin").read_bytes()).hexdigest()=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
        node_env["W102_NATIVE_59984"] = str(work/"rows.bin")
        for _ in range(65):
            remaining = 3450 - int(time.monotonic() - started)
            if remaining < 75:
                break
            prev_count = json.loads(local.read_bytes())["units"] if local.exists() else 0
            subprocess.run(["node", BACKEND, "172",str(local),str(advanced),"12",str(min(300,remaining-45))],
                           check=True,env=node_env)
            if not advanced.exists():
                if local.exists() and json.loads(local.read_bytes())["complete"]:
                    break
                raise RuntimeError("The unfinished frontier did not advance.")
            data = advanced.read_bytes()
            state = json.loads(data)
            assert state["plan_sha256"]==PLAN and state["units"]>prev_count and state["units"]<=prev_count+12
            wrapper = {"specimen":323,"assumption":[1297,33],"world":172,"source_commit":settings["source_commit"],
                       "plan_sha256":PLAN,"run":int(os.environ["GITHUB_RUN_ID"]),"previous_blob":blob,
                       "completed_units":state["units"],"complete":state["complete"],
                       "state_sha256":hashlib.sha256(data).hexdigest(),
                       "state_zlib_base64":base64.b64encode(zlib.compress(data,9)).decode()}
            envelope = (json.dumps(wrapper,separators=(",",":"))+"\n").encode()
            blob=publish(token,blob,envelope,f"mo-460505 w102: verify world 172 signed and geometric steps {prev_count+1} through {state['units']}")
            digest=hashlib.sha256(data).hexdigest()
            print(f"Durable checkpoint {blob}, {state['units']} units, state SHA256 {digest}",flush=True)
            advanced.replace(local)
            if state["complete"]:
                break
        print(json.dumps({"world":172,"latest_blob":blob,
              "complete":local.exists() and json.loads(local.read_bytes())["complete"]}),flush=True)

if __name__ == "__main__":
    main()
