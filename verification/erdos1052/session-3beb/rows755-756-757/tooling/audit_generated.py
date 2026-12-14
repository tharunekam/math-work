"""Audit exact generated candidate bytes without executing any proof checker."""
from pathlib import Path
import hashlib
import json
import re


def binding(path, project):
    data = path.read_bytes()
    return {"path": str(path.relative_to(project)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode()
                                         + b"\0" + data).hexdigest()}


def expand_word(value):
    result, place, actions = 0, 1, 0
    while value:
        if value & 1:
            digit, value = 8, value >> 1
        else:
            digit, value = (1 if value & 2 else 0), value >> 2
        result += place * digit
        place *= 9
        actions += 1
    return result, actions


def signatures(source):
    found = re.findall(r"theorem\s+(position|accepted|closed)\s*:\s*(.*?)\s*:=",
                       source, re.S)
    assert [name for name, _ in found] == ["position", "accepted", "closed"]
    return {name: "".join(statement.split()) for name, statement in found}


def main():
    batch = Path(__file__).resolve().parent.parent
    project = batch.parents[3]
    selection = json.loads((batch / "row-selection.json").read_text())
    nat_list = r"\[(?:[0-9]+(?:, [0-9]+)*)?\]"
    state = r"⟨[0-9]+, " + nat_list + r", ⟨[0-9]+, [0-9]+⟩⟩"
    item = r"\([0-9]+, (?:none|some " + state + r")\)"
    cursor = re.compile(r"\(\[(?:" + item + r"(?:, " + item + r")*)?\], [0-9]+\)")
    rows = []
    for selected in selection["rows"]:
        packet, row = selected["index"], selected["row"]
        evidence, source_dir = batch / f"row{packet}", project / f"lemmas/E1052Session3beb/Row{packet}"
        trace_path = evidence / "logs/generate-32-v1.stdout.log"
        lines = trace_path.read_text().splitlines()
        cursors = []
        for line in lines[:-1]:
            kind, index, literal = line.split("\t")
            assert kind == "CURSOR" and int(index) == len(cursors)
            assert cursor.fullmatch(literal), (packet, index)
            cursors.append(literal)
        assert lines[-1] == "DONE\t" + str(len(cursors) - 1)
        assert cursors[-1] == "([], 0)"
        expanded, encoded_actions = expand_word(int(row["certificate"], 16) >> 7)
        assert cursors[0] == "([(55, some ⟨2048, [31, 223, 607], ⟨1, 1⟩⟩)], " + str(expanded) + ")"
        for index, literal in enumerate(cursors):
            code = int(re.fullmatch(r"\(\[.*\], ([0-9]+)\)", literal)[1])
            assert code == expanded // (9 ** (32 * index))
        data = (source_dir / "Data.lean").read_text()
        emitted = re.findall(r"^def cursor([0-9]+) : Cursor := (.*)$", data, re.M)
        assert [int(index) for index, _ in emitted] == list(range(len(cursors)))
        assert [literal for _, literal in emitted] == cursors
        count = len(cursors) - 1
        expected_names = {"Data.lean", "Initial.lean", "Assembly.lean"} | {
            f"Segment{index:03}.lean" for index in range(count)}
        assert {path.name for path in source_dir.iterdir()} == expected_names
        manifest = json.loads((evidence / "generated-manifest.json").read_text())
        assert manifest["segment_count"] == count and manifest["chunk_actions"] == 32
        assert manifest["generator_stdout_sha256"] == hashlib.sha256(trace_path.read_bytes()).hexdigest()
        assert len(manifest["files"]) == count + 4
        source_bytes = 0
        for recorded in manifest["files"]:
            assert not Path(recorded["path"]).is_absolute()
            actual = binding(project / recorded["path"], project)
            assert all(actual[key] == recorded[key] for key in ["path", "bytes", "sha256"])
            text = (project / recorded["path"]).read_text()
            assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text)
            source_bytes += actual["bytes"]
        original_path = batch / "originals" / selected["module"]["path"]
        original = binding(original_path, project)
        assert original["sha256"] == selected["module"]["sha256"]
        assert original["git_blob_sha1"] == selected["module"]["git_blob"]
        assert signatures(original_path.read_text()) == signatures((source_dir / "Assembly.lean").read_text())
        generation = json.loads((evidence / "generation-validation.json").read_text())
        assert generation["cursor_count"] == len(cursors) and generation["segment_count"] == count
        rows.append({"row": packet, "base": row["base"], "mode": row["mode"],
                     "original_index": row["original_index"], "segment_count": count,
                     "cursor_count": len(cursors), "proof_module_count": count + 3,
                     "source_files_including_contracts": count + 4,
                     "source_bytes_including_contracts": source_bytes,
                     "encoded_actions": encoded_actions, "terminal": "([], 0)",
                     "full_cursor_grammar_valid": True, "all_literal_bytes_match_data": True,
                     "initial_expansion_and_all_residual_codes_match": True,
                     "exact_original_signatures_match": True,
                     "original": original, "generator_stdout": binding(trace_path, project),
                     "generated_manifest": binding(evidence / "generated-manifest.json", project),
                     "generation_elapsed_seconds": generation["elapsed_seconds"],
                     "generation_max_sampled_rss_kib": generation["max_sampled_rss_kib"]})
    review = {"session_id": "sess-20261214-0600-3beb",
              "claim_commit": "a2965fcf1fac8a271500fde3549b81d2886e158c",
              "rows": rows, "proof_status": "UNVERIFIED_GENERATED_CANDIDATES",
              "new_proof_compilation": False, "new_kernel_replay": False,
              "note": "Literal/identity audit only; pending frontier transitions require the separate native proof gate."}
    with (batch / "generation-review.json").open("x") as stream:
        json.dump(review, stream, indent=2)
        stream.write("\n")
    roots = [batch / "tooling"] + [batch / f"row{row}" for row in [755, 756, 757]]
    roots += [project / f"lemmas/E1052Session3beb/Row{row}" for row in [755, 756, 757]]
    paths = [path for root in roots for path in root.rglob("*") if path.is_file()]
    paths.append(batch / "generation-review.json")
    paths = sorted(set(paths))
    files = [binding(path, project) for path in paths]
    all_files = {"session_id": review["session_id"], "claim_commit": review["claim_commit"],
                 "proof_status": review["proof_status"], "file_count": len(files),
                 "bytes": sum(item["bytes"] for item in files), "files": files,
                 "scope": "New generator tooling, three row evidence directories, three proof-source directories and generation review; excludes pre-existing selection/original snapshots and separately owned foundation/controls.",
                 "manifest_self_excluded": True}
    with (batch / "generated-files-manifest.json").open("x") as stream:
        json.dump(all_files, stream, indent=2)
        stream.write("\n")
    print(json.dumps({"rows": rows, "all_new_files": len(files),
                      "manifest": str(batch / "generated-files-manifest.json")}, indent=2))


if __name__ == "__main__":
    main()
