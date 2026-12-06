"""Preserve the byte-exact strict H2 geometry receipt after checking all original source bytes."""
import base64
from hashlib import sha1, sha256
from io import BytesIO
import json
import subprocess
from zipfile import ZipFile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w241"
SOURCE = "ee2682068b1ca2d58aab5efe5dcf52d1cf75af2f"
ARTIFACT = 15961812926
RUN = 47582699179
DIGEST = "797b2a60075af434178ba8d323887394b06509f768ac320502a0cae7886827d0"
ARCHIVE_PATH = "research/math-fleet/workers/w241/verification/strict-optimal-original.zip"
SOURCE_ROOT = "research/math-fleet/workers/w241/sharpness/"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = [
    "Conclusion", "OrderedRun", "ConvexUnion", "SeparatedInteriors", "ConvexWitness",
    "ParityWitness", "SharpH2", "SharpHexagon", "EndpointWitness", "HexagonLower",
    "FiniteLower", "ExtremalH2", "OutcomeCriterion", "SharpShapes", "ParityConverse",
    "OptimalHexagon", "OptimalShapes",
]
FINAL = {
    "W241Bounds.bounded_outcome_for_H2", "W241Bounds.sharp_joined_chains",
    "W241Bounds.sharp_H2_hexagon", "W241Bounds.OrderedRun.all_even_iff_middle",
    "W241Bounds.OrderedRun.bounded_even_iff_joined", "W241Bounds.sharp_H2_hexagon_iff",
    "W241Bounds.sharp_H2_shapes_iff",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def api(route, payload=None, method="POST"):
    command = ["gh", "api", "repos/" + REPO + "/" + route]
    if payload is None:
        return json.loads(subprocess.check_output(command))
    return json.loads(subprocess.check_output(
        [*command, "--method", method, "--input", "-"],
        input=json.dumps(payload).encode(),
    ))


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_bytes(module):
    if module == "Conclusion":
        return b"import SlicedConclusion\n\n#print axioms W241Bounds.bounded_outcome_for_H2\n"
    meta = api("contents/" + SOURCE_ROOT + module + ".lean?ref=" + SOURCE)
    data = base64.b64decode(meta["content"])
    if blob(data) != meta["sha"]:
        raise ValueError("original Git source differs for " + module)
    return data


def validate(packet):
    with ZipFile(BytesIO(packet)) as archive:
        if archive.testzip() is not None:
            raise ValueError("original ZIP CRC failed")
        report = json.loads(archive.read("official.json"))
        runtime = json.loads(archive.read("windows-runtime.json"))
        if report["worker"] != SOURCE or runtime["worker"] != SOURCE:
            raise ValueError("unexpected worker source")
        if report["complete"] is not True or report["exit"] != 0 or \
                runtime["complete"] is not True or runtime["exit"] != 0:
            raise ValueError("incomplete original native check")
        if report["mathlib"] != MATHLIB or runtime["mathlib"] != MATHLIB or runtime["kernel"] != KERNEL:
            raise ValueError("unexpected original pinned environment")
        if KERNEL not in report["lean"] or "version 4.33.1" not in report["lean"]:
            raise ValueError("unexpected original Lean kernel")
        if set(report["modules"]) != set(MODULES) or set(report["verified"]) != FINAL:
            raise ValueError("incomplete original theorem coverage")
        for theorem, axioms in report["verified"].items():
            if set(axioms) - ALLOWED:
                raise ValueError("unexpected axiom in " + theorem)
        reviewed = []
        for module in MODULES:
            row = report["modules"][module]
            if row["exit"] != 0 or row["stderr"] or "sorryAx" in row["stdout"]:
                raise ValueError("unclean original module " + module)
            if row["command"][1:] != ["-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]:
                raise ValueError("strict compiler command differs for " + module)
            data = source_bytes(module)
            if sha256(data).hexdigest() != row["source"]:
                raise ValueError("compiled source digest differs for " + module)
            reviewed.append({"module": module, "source_sha256": row["source"], "exit": row["exit"],
                             "seconds": row["seconds"], "command": row["command"]})
        return reviewed


def archive_original(packet, reviewed):
    expected_blob = blob(packet)
    created_blob = api("git/blobs", {"encoding": "base64", "content": base64.b64encode(packet).decode()})["sha"]
    if created_blob != expected_blob:
        raise ValueError("Git archive blob differs")
    for attempt in range(4):
        head = api("git/ref/heads/" + BRANCH)["object"]["sha"]
        present = subprocess.run(
            ["gh", "api", "repos/" + REPO + "/contents/" + ARCHIVE_PATH + "?ref=" + head],
            capture_output=True,
        )
        if present.returncode == 0:
            if json.loads(present.stdout)["sha"] != expected_blob:
                raise ValueError("existing archive differs")
            return {"status": "already archived", "head": head, "git_blob": expected_blob,
                    "artifact": ARTIFACT, "reviewed": reviewed}
        if "404" not in present.stderr.decode():
            raise RuntimeError("cannot establish that the archive path is unused")
        tree = api("git/commits/" + head)["tree"]["sha"]
        next_tree = api("git/trees", {
            "base_tree": tree,
            "tree": [{"path": ARCHIVE_PATH, "type": "blob", "mode": "100644", "sha": expected_blob}],
        })["sha"]
        commit = api("git/commits", {
            "parents": [head], "tree": next_tree,
            "message": "Archive byte-exact strict acceptance of all 17 H2 geometry modules; 0 sorry",
        })["sha"]
        update = subprocess.run(
            ["gh", "api", "--method", "PATCH", "repos/" + REPO + "/git/refs/heads/" + BRANCH, "--input", "-"],
            input=json.dumps({"sha": commit, "force": False}).encode(), capture_output=True,
        )
        if update.returncode != 0:
            if api("git/ref/heads/" + BRANCH)["object"]["sha"] != head:
                continue
            raise RuntimeError("guarded non-force update failed")
        visible = api("git/ref/heads/" + BRANCH)["object"]["sha"]
        if api("contents/" + ARCHIVE_PATH + "?ref=" + visible)["sha"] != expected_blob:
            raise ValueError("exact archive readback differs")
        return {"status": "archived", "head": visible, "commit": commit, "git_blob": expected_blob,
                "artifact": ARTIFACT, "reviewed": reviewed}
    raise RuntimeError("concurrent worker writes prevented the archive append")


def main():
    meta = api("actions/artifacts/" + str(ARTIFACT))
    if meta["digest"] != "sha256:" + DIGEST or meta["workflow_run"]["id"] != RUN or \
            meta["workflow_run"]["head_sha"] != SOURCE:
        raise ValueError("original archive metadata differs")
    packet = subprocess.check_output(
        ["gh", "api", "repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT) + "/zip"]
    )
    if len(packet) != 230477 or sha256(packet).hexdigest() != DIGEST:
        raise ValueError("original ZIP bytes differ")
    reviewed = validate(packet)
    print(json.dumps(archive_original(packet, reviewed), sort_keys=True))


if __name__ == "__main__":
    main()
