#!/usr/bin/env python3
"""Independently reconcile the unchanged retained row726 compact proof artifact.
This reader hashes actual ZIP/source/object/stream bytes and checks recorded CI
execution. It executes neither Lean nor the original harness. Source and artifact
identities are fixed below; the external file records independent GitHub reads.
"""
import argparse, base64, datetime as dt, hashlib, json, re, stat, zipfile
from pathlib import Path, PurePosixPath

CONTROL = "4ccdf3aaccb4a6605ca77fc5b7453e5e15d2e9fe"
SOURCE = "9ca23ca3d1727737c81a06f39f27e8fea1d185b9"
ORIGINAL = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
ZIP_SHA = "b6e07f15d86f40d4ddccd709cfc13f3e4e5df56a33b9f685396051ef17a7fdbd"
RUN, JOB, ARTIFACT = 49261198345, 151555328281, 16739280380
NS = "E1052Session9a73.Row726"
MOD = "lemmas." + NS
PREFIX = "verification/erdos1052/session-9a73/row726"
GATE_PREFIX = "verification/erdos1052/session-a4gm/row726/compact-gate"
SESSION = "sess-20261214-0603-a4gm"
POLICY = dict(command_timeout_seconds=300, host_headroom_mib=512,
    job_budget_seconds=2700, lean_heap_mib=3500, lean_num_threads=1,
    output_mib=32, rss_limit_mib=3500, rss_poll_seconds=0.05)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FINAL = [NS + "." + s for s in ("position", "configuration_valid",
    "base_positive", "cutoff_gt_four", "denominator_positive", "initial_code",
    "terminal_code", "complete_frontier", "residual_closed", "accepted", "closed")]
FINAL += ["E1052Session9a73.Row726Audit." + s for s in (
    "exact_original_position", "exact_original_test", "exact_original_closure")]
NAMES = [NS + "." + n + f"{i:03d}" for i in range(27)
         for n in ("checked", "transition")] + FINAL
ORDER = ["PureNumericDefault", "lemmas.H3ResidualF2f3.Composition",
    "lemmas.H3SegmentedF2f3.Adapter", "lemmas.E1052Session9a73.Frontier",
    MOD + ".Checkpoints"] + [MOD + f".Batch{i:03d}" for i in range(4)]
ORDER += [MOD + ".Final", "FinalAudit7269a73", "FullNamedAudit7269a73"]
OFFSETS = list(range(0, 833, 32)) + [861]
FOUNDATION = [
    "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
    "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
    "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
    "da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4"]
BINARIES = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
ARCHIVE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def need(ok, label):
    if not ok:
        raise AssertionError(label)

def pairs(items):
    d = {}
    for k, v in items:
        need(k not in d, "duplicate JSON key: " + k)
        d[k] = v
    return d

def parse(raw):
    return json.loads(raw, object_pairs_hook=pairs,
        parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))

def bind(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def bound(raw, rec, label):
    actual = bind(raw)
    for k in ("bytes", "sha256", "git_blob"):
        if k in rec:
            need(actual[k] == rec[k], label + ": " + k)
    return actual

def squash(s):
    return re.sub(r"\s+", "", s)

def code_only(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif s.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if s[i] == "\n" else " "); i += 1
        elif s.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0: j = len(s)
            out.append(" " * (j-i)); i = j
        elif s[i] == '"':
            out.append(" "); i += 1
            while i < len(s) and s[i] != '"':
                if s[i] == "\\":
                    out.append("  "); i += 2
                else:
                    out.append("\n" if s[i] == "\n" else " "); i += 1
            need(i < len(s), "unterminated string")
            out.append(" "); i += 1
        else:
            out.append(s[i]); i += 1
    need(depth == 0, "unterminated comment")
    return "".join(out)

def body(s):
    start = "import " + MOD + ".Checkpoints\n\nnamespace " + NS + "\n\n"
    end = "\nend " + NS + "\n"
    need(s.startswith(start) and s.endswith(end), "segment framing")
    return s[len(start):-len(end)].strip() + "\n"

def theorem_type(s, name):
    found = re.findall(r"\btheorem\s+" + re.escape(name) + r"\s*:\s*(.*?)\s*:=", s, re.S)
    need(len(found) == 1, "one closed theorem type: " + name)
    return squash(found[0])

def reports(raw, expected):
    result, order = {}, []
    for line in raw.decode().splitlines():
        need(line.strip(), "blank compiler diagnostic")
        item = parse(line)
        need(item.get("severity") == "information", "non-information source output")
        text = " ".join(item.get("data", "").split())
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
        need(m is not None, "unexpected source diagnostic")
        name = m[1]
        axioms = [] if m[2] is None else [a.strip() for a in m[2].split(",") if a.strip()]
        need(name not in result and len(axioms) == len(set(axioms)), "duplicate axiom/name")
        need(set(axioms) <= ALLOWED, "nonstandard axiom")
        order.append(name); result[name] = axioms
    need(order == expected, "exact ordered axiom target list")
    return result

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--zip", type=Path, required=True)
    ap.add_argument("--external", type=Path, required=True)
    ap.add_argument("--job-log", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    a = ap.parse_args()
    e = parse(a.external.read_bytes())
    need(e["source_checkpoint"] == SOURCE and e["control_checkpoint"] == CONTROL
         and e["original_source_commit"] == ORIGINAL, "immutable external pins")
    rawzip = a.zip.read_bytes()
    need(len(rawzip) == 3636611 and bind(rawzip)["sha256"] == ZIP_SHA, "actual ZIP digest/size")
    art = e["artifact"]
    need(art["id"] == ARTIFACT and art["size_in_bytes"] == len(rawzip)
         and art["digest"] == "sha256:" + ZIP_SHA and art["expired"] is False
         and art["workflow_run"]["id"] == RUN and art["workflow_run"]["head_sha"] == CONTROL,
         "artifact API identity")
    run = e["run"]
    need(run["id"] == RUN and run["head_sha"] == CONTROL and run["status"] == "completed"
         and run["conclusion"] == "success" and run["event"] == "push"
         and run["run_attempt"] == 1 and run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052"
         and run["path"] == ".github/workflows/e1052-row726-a4gm-compact.yml", "actual run API")
    need(len(e["jobs"]) == 1, "one actual job")
    job = e["jobs"][0]
    need(job["id"] == JOB and job["run_id"] == RUN and job["status"] == "completed"
         and job["conclusion"] == "success", "actual job API")
    need(all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]),
         "all actual steps succeeded")
    need("Run selected bounded source and native gates" in [s["name"] for s in job["steps"]],
         "proof step exists")
    with zipfile.ZipFile(a.zip) as z:
        info = z.infolist(); names = [i.filename for i in info]
        need(len(names) == len(set(names)) == 197, "197 unique ZIP members")
        for i in info:
            p = PurePosixPath(i.filename)
            need(str(p) == i.filename and not p.is_absolute() and ".." not in p.parts
                 and not i.is_dir() and not (i.flag_bits & 1)
                 and not stat.S_ISLNK(i.external_attr >> 16), "ordinary safe ZIP member")
        need(z.testzip() is None, "ZIP CRC")
        data = {i.filename: z.read(i) for i in info}
    need(sum(map(len, data.values())) == 12321942, "expanded byte total")
    j = lambda n: parse(data[n])
    evidence = j("evidence-index.json")
    need(len(evidence) == 195 and len({x["path"] for x in evidence}) == 195, "full evidence index")
    need({x["path"] for x in evidence} == set(data) - {"evidence-index.json", "critical-export-index.json"},
         "complete artifact coverage")
    for x in evidence: bound(data[x["path"]], x, "evidence " + x["path"])
    critical = j("critical-export-index.json")
    need(critical["format"] == "raw-base64-utf8-v1" and critical["compression"] is None
         and critical["chunk_bytes"] == 12000, "original export format")
    need(len(critical["files"]) == 75 and len({x["path"] for x in critical["files"]}) == 75,
         "75 distinct critical files")
    for x in critical["files"]: bound(data[x["path"]], x, "critical " + x["path"])
    log = a.job_log.read_bytes(); bound(log, e["joblog"], "independently fetched job log")
    exported, chunks, command_logs, summaries = {}, {}, [], []
    for line in log.decode().splitlines():
        m = re.match(r"^\ufeff?\S+Z ROW726A4GM_(EXPORT|COMMAND|SUMMARY) (.*)$", line)
        if not m: continue
        x = parse(m[2])
        if m[1] == "COMMAND": command_logs.append(x); continue
        if m[1] == "SUMMARY": summaries.append(x); continue
        path = x["path"]
        need(x["encoding"] == "base64" and x["compression"] is None, "raw export encoding")
        need(isinstance(x["part"], int) and 1 <= x["part"] <= x["parts"], "chunk range")
        group = chunks.setdefault(path, [])
        need(x["part"] == len(group) + 1, "ordered nonduplicate chunks")
        need(not group or all(x[k] == group[0][k] for k in ("path", "bytes", "sha256", "parts")),
             "consistent chunk metadata")
        b = base64.b64decode(x["base64"], validate=True)
        need(len(b) <= 12000 and (x["part"] == x["parts"] or len(b) == 12000), "chunk size")
        group.append(x)
    need(set(chunks) == {x["path"] for x in critical["files"]} | {"critical-export-index.json"},
         "exact logged export coverage")
    for path, group in chunks.items():
        need(len(group) == group[0]["parts"], "complete chunks")
        raw = b"".join(base64.b64decode(x["base64"], validate=True) for x in group)
        bound(raw, group[0], "logged export " + path)
        need(raw == data[path], "actual ZIP/log byte identity " + path)
        exported[path] = bind(raw)
    m, r = j("harness/manifest.json"), j("receipt.json")
    need(r["success"] is True and r["status"] == "ROW726_ACCEPTED"
         and r["original_row_726_proved"] is True and r["whole_H3_proved"] is False
         and r["stock_verdict"] is None and r["mode"] == "full"
         and r["control_head"] == CONTROL and r["session_id"] == SESSION
         and r["resource_policy"] == POLICY, "exact successful finite-row receipt")
    w = r["workflow"]
    for k, v in {"GITHUB_RUN_ID":str(RUN), "GITHUB_RUN_ATTEMPT":"1", "GITHUB_SHA":CONTROL,
        "GITHUB_REF":"refs/heads/swarm/problem-Erdos1052.erdos_1052",
        "GITHUB_REPOSITORY":"tharunekam/math-work", "GITHUB_EVENT_NAME":"push",
        "RUNNER_OS":"Linux", "RUNNER_ARCH":"X64"}.items():
        need(w[k] == v, "receipt workflow " + k)
    need("not --fresh" in r["kernel_replay_semantics"], "target-only replay disclosure")
    for x in e["controls"]: bound(data["harness/" + x["path"]], x, "immutable control " + x["path"])
    launch = j("harness/launch.json")
    need(launch["enabled"] is True and launch["mode"] == "full" and launch["session_id"] == SESSION,
         "actual active full launch")
    for name, sha in launch["pins"].items():
        need(bind(data["harness/" + name])["sha256"] == sha, "launch control pin " + name)
    for rk, path in [("runner_sha256", "verify.py"), ("manifest_sha256", "manifest.json"),
                     ("launch_sha256", "launch.json")]:
        need(r[rk] == bind(data["harness/" + path])["sha256"], "receipt harness binding")
    need(m["source_checkpoint"] == SOURCE and m["original_source_commit"] == ORIGINAL
         and m["resource_policy"] == POLICY and m["allowed_axioms"] == sorted(ALLOWED),
         "frozen manifest scope/policy")
    need(m["claim_commit"] == "bf275fa7849e1b99ca7ad9ace4e0ca64684c6232"
         and m["source_provenance"] == {"session_id":"sess-20261214-0600-9a73",
             "claim_commit":"1c7d5320e58b28e03e4db80deb68a2ffb5b50080",
             "scope":"h3_row726_ordinary16693_compact_9a73","checkpoint":SOURCE},
         "preserved original source provenance and distinct takeover executor")
    stages = m["stage"]
    selected = m["foundation"] + stages["segment_modules"] + [
        stages["final"], stages["literal_audit"], stages["named_audit"]]
    need([s["module"] for s in selected] == ORDER and len(selected) == 12, "fixed 12-module closure")
    need([s["sha256"] for s in selected[:4]] == FOUNDATION, "unchanged original/generic sources")
    need([s["segments"] for s in stages["segment_modules"]] ==
         [list(range(8)), list(range(8,16)), list(range(16,24)), list(range(24,27))],
         "exact disjoint four-batch coverage")
    need(stages["frozen"] is True and stages["selected_source_bytes"] == 404535
         and sum(x["bytes"] for x in selected) == 404535, "frozen closure byte total")
    originals = m["original_segments"]
    need([x["index"] for x in originals] == list(range(27)), "all 27 original segments")
    source_by_path = {x["repo_path"]: x for x in e["sources"]}
    need(len(source_by_path) == 39, "39 independently fetched source records")
    expected_source_paths = {x["repo_path"] for x in selected + originals}
    need(set(source_by_path) == expected_source_paths, "independent source coverage")
    for path, item in source_by_path.items():
        bound(data["inputs/" + path], item, "immutable source " + path)
    for item in m["inputs"] + selected + originals:
        bound(data["inputs/" + item["repo_path"]], item, "manifest input " + item["repo_path"])
    need({p[7:] for p in data if p.startswith("inputs/")} ==
         expected_source_paths | {x["repo_path"] for x in m["inputs"]}, "no extra or missing input")
    header_path = "inputs/" + m["original_header"]["repo_path"]
    original_header = e["original_header"]["content"].encode()
    need(data[header_path] == original_header, "original header byte identity")
    bound(original_header, e["original_header"], "original 61fa header")
    packet_path = "inputs/" + PREFIX + "/source-packet.json"
    bound(data[packet_path], e["source_packet"], "immutable source packet")
    packet = j(packet_path); target = m["target"]; origrow = e["original_manifest"]["row"]
    for k in ("mode", "base", "original_index", "certificate"):
        need(target[k] == origrow[k] == packet["target"][k], "original target " + k)
    need(target["packet_index"] == 726 and target["mode"] == "ordinary"
         and target["base"] == 16693 and target["original_index"] == 518
         and target["exponent"] == 53 and target["cut_exponent"] == 45
         and target["encoded_actions"] == 858 and target["terminal_actions"] == 861
         and target["trailing_zero_actions"] == 3 and target["segment_count"] == 27
         and target["checkpoint_offsets"] == OFFSETS, "exact original target and all terminal actions")
    failure = e["original_failure_dataset"]["record"]
    need(failure["index"] == 726 and failure["original_record"]["row"] == origrow
         and failure["original_compile_command"]["exit_code"] == 1
         and failure["original_record"]["verified"] is False, "prior failed original preserved")
    bound(failure["compile_stdout"].encode(), {"sha256": failure["original_compile_command"]["stdout_sha256"]},
          "prior failure raw stdout")
    bound(failure["compile_stderr"].encode(), {"sha256": failure["original_compile_command"]["stderr_sha256"]},
          "prior failure raw stderr")
    source_facts, earlier, all_reports = [], set(), {}
    for item in selected:
        raw = data["inputs/" + item["repo_path"]]; src = code_only(raw.decode())
        imports = re.findall(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)\s*$", src)
        need(imports == item["imports"], "exact selected imports")
        need(all(x in earlier or x == "Init" or x.startswith("Init.") for x in imports),
             "closed ordered non-core imports")
        need(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|ofReduceBool|skipKernelTC|trustLevel)\b", src),
             "no forbidden source construct")
        need(not re.search(r"(?m)^\s*(?:#(?:eval|reduce|check|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)", src),
             "no additional source execution")
        targets = re.findall(r"(?m)^\s*#print axioms ([A-Za-z0-9_.']+)\s*$", src)
        expected = FINAL if item["module"] == "FinalAudit7269a73" else (
            NAMES if item["module"] == "FullNamedAudit7269a73" else [])
        need(targets == expected == item.get("axiom_targets", []), "fixed named source directives")
        need(src.count("#") == len(targets), "no other directives")
        earlier.add(item["module"])
        source_facts.append({"module": item["module"], "source_sha256": bind(raw)["sha256"],
                             "bytes": len(raw), "imports": imports})
    for i, x in enumerate(originals):
        need((x["start_action"], x["end_action"], x["fuel"]) ==
             (OFFSETS[i], OFFSETS[i+1], OFFSETS[i+1]-OFFSETS[i]), "segment action boundary")
        s = body(data["inputs/" + x["repo_path"]].decode())
        need(bind(s.encode())["sha256"] == x["body_sha256"], "segment body hash")
        template = f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked{i:03d} :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16693 53 .ordinary cut {x['fuel']} root
    path{i:03d} (codeAt {OFFSETS[i]}) path{i+1:03d} (codeAt {OFFSETS[i+1]}) = true := by decide +kernel
theorem transition{i:03d} :
    R path{i:03d} (codeAt {OFFSETS[i]}) = R path{i+1:03d} (codeAt {OFFSETS[i+1]}) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16693 53 .ordinary cut {x['fuel']} root
    path{i:03d} (codeAt {OFFSETS[i]}) path{i+1:03d} (codeAt {OFFSETS[i+1]}) checked{i:03d}
"""
        need(squash(s) == squash(template), "unweakened exact segment theorem")
    for item in stages["segment_modules"]:
        expected = "\n".join(body(data["inputs/" + originals[i]["repo_path"]].decode())
                            for i in item["segments"])
        need(body(data["inputs/" + item["repo_path"]].decode()) == expected,
             "batch is exact original theorem bodies")
    cp = data["inputs/" + selected[4]["repo_path"]].decode()
    need(re.findall(r"def cell : Nat := (0x[0-9a-f]+)", cp) == [target["certificate"]],
         "checkpoint literal")
    for declaration in ("def cut : Nat := 2 ^ (cell % 128)",
        "def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)",
        "def codeAt (n : Nat) : Nat := initialCode / 9 ^ n",
        "(55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)"):
        need(declaration in cp, "original decoder/cursor constant")
    paths = re.findall(r"(?m)^def path(\d{3}) : Option E1052Session9a73.Path := (.*)$", cp)
    need([int(x[0]) for x in paths] == list(range(28)), "28 compact paths")
    need(paths[0][1] == "some []" and paths[-1][1] == "none", "initial and terminal frontier")
    need(all(re.fullmatch(r"some \[(?:\(\d+,\d+\)(?:,\(\d+,\d+\))*)?\]", p) for _,p in paths[:-1]),
         "complete compact path literals")
    word, digits = int(target["certificate"], 16) >> 7, []
    while word:
        if word & 1: digits.append(8); word >>= 1
        else: digits.append((word >> 1) & 1); word >>= 2
    need(len(digits) == 858 and int(target["certificate"], 16) % 128 == 45, "independent packed-tail count/cut")
    expanded = sum(d * 9 ** i for i,d in enumerate(digits))
    need(expanded // 9**857 > 0 and expanded // 9**858 == 0 and expanded // 9**861 == 0,
         "exact final encoded boundary and three zero-code actions")
    final_text = data["inputs/" + stages["final"]["repo_path"]].decode()
    need(re.findall(r":= transition(\d{3})", final_text) == [f"{i:03d}" for i in range(27)],
         "complete final composition")
    need(theorem_type(final_text, "accepted") == squash("test .ordinary 16693 cell = true")
         and theorem_type(final_text, "closed") == squash("(searchMode 16693 53 .ordinary).unresolved = 0"),
         "closed exact final contracts")
    need("cell configuration_valid base_positive\n    cutoff_gt_four denominator_positive result" in final_text,
         "all four original test guards")
    final_body = final_text[final_text.index("\n/-!"):]
    need(bind(final_body.encode())["sha256"] == m["final_nonimport_sha256"], "retained final mathematics")
    literal = code_only(data["inputs/" + stages["literal_audit"]["repo_path"]].decode())
    need(not re.search(r"\b(variable|include|omit|instance)\b", literal), "no literal ambient premise")
    for old,new in [("position","exact_original_position"), ("accepted","exact_original_test"),
                    ("closed","exact_original_closure")]:
        need(theorem_type(literal,new) == theorem_type(original_header.decode(),old),
             "unweakened original literal type " + old)
    need(r["verified_source_bindings"] == selected, "receipt exact selected source bindings")
    source_manifest = j("source-manifest.json")
    need(source_manifest["mode"] == "full" and source_manifest["selected_source_bytes"] == 404535
         and len(source_manifest["sources"]) == 12, "source manifest closure")
    for item,fact in zip(selected,source_manifest["sources"]):
        need({k:fact[k] for k in item} == item and
             fact["source_audit"] == {"module":item["module"],"imports":item["imports"],"source_scan":"passed"},
             "source audit record")
    native_index = j("native-manifest.json")
    need(len(native_index) == 24 and len({x["path"] for x in native_index}) == 24, "24 native files")
    expected_native = {n.replace(".","/")+s for n in ORDER for s in (".lean",".olean")}
    need({x["path"] for x in native_index} == expected_native and
         {p[7:] for p in data if p.startswith("native/")} == expected_native, "native closure inventory")
    for item in native_index: bound(data["native/"+item["path"]],item,"actual native bytes")
    need(set(r["modules"]) == set(ORDER), "receipt exact module inventory")
    commands = j("commands.json")
    need(len(commands) == r["command_count"] == 26 and command_logs == commands, "26 log/receipt commands")
    expected_labels = ["install-lean","lean-version"] + [
        n+s for n in ORDER for s in (".source",".native")]
    need([c["label"] for c in commands] == expected_labels, "exact command order")
    workspace = "/home/runner/work/math-work/math-work"
    work = workspace + "/result/native"
    bindir = "/home/runner/work/_temp/ced9-lean/lean-4.33.1-linux/bin"
    env = {"PATH":bindir+":/usr/bin:/bin","LEAN_PATH":work,"LEAN_NUM_THREADS":"1",
           "LEAN_IMPORT_WORKERS":"1","LANG":"C.UTF-8","LC_ALL":"C.UTF-8"}
    flags = ["--trust=0","-j1","-M3500","-DElab.async=false","-DwarningAsError=true",
             "-DautoImplicit=false","-DrelaxedAutoImplicit=false","--json"]
    max_sample, max_wait, max_time, sample_count = 0,0,0,0
    for i,c in enumerate(commands):
        need(c["index"] == i and c["status"] == "passed" and c["exit_code"] == 0
             and c["resource_policy"] == POLICY and not any(c[k] for k in
             ("timed_out","memory_limit_hit","output_limit_hit")) and not c.get("failure_reason"),
             "successful bounded command " + str(i))
        need(0 <= c["elapsed_seconds"] <= c["timeout_seconds"] <= 300, "per-command time ceiling")
        prefix = f"logs/{i:03d}-{c['label']}"
        need(j(prefix+".json") == c, "full command sidecar")
        for key,suffix in (("stdout",".stdout"),("stderr",".stderr"),("resources",".resources.jsonl")):
            need(c[key]["path"] == prefix+suffix, "exact stream path")
            bound(data[prefix+suffix],c[key],"raw "+key)
        samples = [parse(line) for line in data[prefix+".resources.jsonl"].decode().splitlines()]
        need(samples and all(x["seconds"] >= 0 and x["rss_bytes"] >= 0
            and isinstance(x["rss_bytes"],int) and all(isinstance(pid,int) and pid>0 for pid in x["pids"])
            for x in samples), "raw process-group samples")
        need(all(x["seconds"] <= y["seconds"] for x,y in zip(samples,samples[1:])), "sample order")
        need(samples[-1]["seconds"] <= c["elapsed_seconds"] and
             max(x["rss_bytes"] for x in samples) == c["sampled_group_peak_rss_bytes"],
             "sample-derived resource peak")
        need(max(c["sampled_group_peak_rss_bytes"],c["wait4_peak_rss_bytes"]) <= 3500*1024**2,
             "sampled and wait4 RSS ceilings")
        need(c["stdout"]["bytes"] + c["stderr"]["bytes"] <= 32*1024**2, "output bound")
        max_sample=max(max_sample,c["sampled_group_peak_rss_bytes"])
        max_wait=max(max_wait,c["wait4_peak_rss_bytes"])
        max_time=max(max_time,c["elapsed_seconds"]); sample_count += len(samples)
        if i == 0:
            need(c["argv"] == ["bash",workspace+"/control/"+GATE_PREFIX+"/install-lean.sh"]
                 and c["cwd"] == workspace, "exact original installer command")
        else:
            need(c["environment"] == env and c["cwd"] == work, "isolated proof-tool environment")
    tc = j("toolchain.json")
    need(tc["verified_archive_sha256"] == ARCHIVE and tc["binary_sha256"] == BINARIES
         and LEAN_COMMIT in tc["lean_version"] and "version 4.33.1," in tc["lean_version"],
         "authenticated recorded toolchain")
    need(commands[1]["argv"] == [bindir+"/lean","--version"] and
         data[commands[1]["stdout"]["path"]].decode().strip() == tc["lean_version"] and
         not data[commands[1]["stderr"]["path"]], "actual exact compiler version command")
    need(r["toolchain"]["archive_sha256"] == ARCHIVE and r["toolchain"]["binary_sha256"] == BINARIES
         and r["toolchain"]["version"] == tc["lean_version"] and r["toolchain"]["mathlib_loaded"] is False,
         "receipt toolchain provenance")
    object_facts=[]
    for k,item in enumerate(selected):
        name=item["module"]; rel=name.replace(".","/")+".lean"; obj=rel[:-5]+".olean"
        compile_cmd,replay_cmd=commands[2+2*k:4+2*k]
        need(compile_cmd["argv"] == [bindir+"/lean",*flags,"-o",obj,rel], "exact strict source invocation")
        need(replay_cmd["argv"] == [bindir+"/leanchecker","-v",name], "exact independent target replay")
        need(not data[compile_cmd["stderr"]["path"]] and not data[replay_cmd["stderr"]["path"]],
             "clean proof-tool stderr")
        targets=FINAL if name=="FinalAudit7269a73" else NAMES if name=="FullNamedAudit7269a73" else []
        report=reports(data[compile_cmd["stdout"]["path"]],targets)
        if targets: all_reports[name]=report
        need(data[replay_cmd["stdout"]["path"]] == ("replaying "+name+"\n").encode(),
             "exact target-only replay marker")
        record=r["modules"][name]
        need(j("modules/"+name+".json")==record and record["source"]==item and
             record["verified"] is True and record["compile_passed"] is True
             and record["native_replay_passed"] is True, "module compile/replay success")
        need(set(record["native_files"]) == {rel,obj}, "module exact source/object pair")
        for p,b in record["native_files"].items(): bound(data["native/"+p],b,"module native binding")
        need(data["native/"+rel] == data["inputs/"+item["repo_path"]], "staged source unchanged")
        need(len(data["native/"+obj])>0, "nonempty actual replayed object")
        object_facts.append({"module":name,"source":bind(data["native/"+rel]),
                             "object":bind(data["native/"+obj])})
    need(all_reports == r["axiom_reports"] and sum(map(len,all_reports.values())) == 82,
         "all 82 actual printed reports")
    need(len(set().union(*(set(x) for x in all_reports.values()))) == 68, "68 unique audited targets")
    need(all(all_reports["FinalAudit7269a73"][n] == all_reports["FullNamedAudit7269a73"][n]
             for n in FINAL), "repeated final report consistency")
    host=j("host-environment.json")
    need(host["resource_policy"]==POLICY and host["required_available_bytes"]==4012*1024**2
         and host["effective_available_bytes"]>=host["required_available_bytes"], "actual host headroom")
    memory=re.search(r"(?m)^MemAvailable:\s+(\d+) kB$",host["files"]["/proc/meminfo"])
    need(memory is not None, "recorded host available memory")
    limits=[int(memory[1])*1024]
    for path,text in host["files"].items():
        if path.endswith("/memory.max") or path.endswith("/memory.limit_in_bytes"):
            current=path.rsplit("/",1)[0]+("/memory.current" if path.endswith("/memory.max") else "/memory.usage_in_bytes")
            if text.strip() != "max" and current in host["files"]:
                limits.append(max(0,int(text)-int(host["files"][current])))
    need(min(limits)==host["effective_available_bytes"], "independent effective headroom calculation")
    admission = j("admission.json")
    need(admission["status"] == "READY" and admission["success"] is False
         and admission["original_row_726_proved"] is False
         and admission["control_head"] == CONTROL and admission["mode"] == "full"
         and admission["session_id"] == SESSION, "exact source admission receipt")
    summary_keys = ("session_id","scope","mode","status","success","control_head",
                    "original_row_726_proved","error")
    need(summaries == [{k:entry.get(k) for k in summary_keys}
                      for entry in (admission,r)],
         "exact ordered admission and final log summaries")
    need((dt.datetime.fromisoformat(r["finished_utc"])-dt.datetime.fromisoformat(r["started_utc"])).total_seconds()
         <= 2700, "total proof gate budget")
    result={"schema_version":1,"reviewer_session":"sess-20261214-0603-a4gm",
        "source_session":"sess-20261214-0600-9a73","executor_session":SESSION,"status":"PASS","artifact_id":ARTIFACT,"run_id":RUN,"job_id":JOB,
        "control_commit":CONTROL,"source_commit":SOURCE,"original_commit":ORIGINAL,
        "zip":bind(rawzip),"zip_entries":197,"expanded_bytes":12321942,
        "evidence_index_entries":195,"logged_export_files":len(exported),
        "logged_export_chunks":sum(map(len,chunks.values())),
        "receipt":bind(data["receipt.json"]),"job_log":bind(log),
        "external_bindings":bind(a.external.read_bytes()),
        "review_program":bind(Path(__file__).read_bytes()),
        "selected_modules":12,"strict_source_compiles":12,"separate_target_replays":12,
        "installer_and_version_commands":2,"total_commands":26,
        "source_blob_bindings":39,"original_segments":27,"batched_segments":27,
        "checkpoint_count":28,"encoded_actions":858,"all_actions":861,"trailing_zero_actions":3,
        "unique_named_axiom_targets":68,"actual_printed_reports":82,
        "observed_axioms":sorted(set(a for d in all_reports.values() for values in d.values() for a in values)),
        "policy":POLICY,"max_elapsed_seconds":max_time,"max_sampled_group_rss_bytes":max_sample,
        "max_wait4_rss_bytes":max_wait,"raw_resource_samples":sample_count,
        "required_host_bytes":host["required_available_bytes"],
        "observed_available_host_bytes":host["effective_available_bytes"],
        "source_object_bindings":object_facts,"axiom_reports":all_reports,
        "scope":{"original_row_726_proved":True,"whole_H3_proved":False,"stock_verdict":None,
                 "fresh_transitive_replay":False,"new_lean_execution":False,
                 "downloaded_zip_bytes_independently_hashed":True},
        "prior_failure_preserved":e["original_failure_dataset"],
        "limitations":["Actual CI target replays are recorded, not rerun by this reviewer.",
            "Official Lean archive/binary hashes are recorded by the authenticated original installer; the artifact does not contain the compiler binaries.",
            "No stock Open Math Agents verdict or whole-H3/root theorem is claimed."]}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:result[k] for k in ("status","run_id","receipt","selected_modules",
        "strict_source_compiles","separate_target_replays","total_commands","unique_named_axiom_targets",
        "actual_printed_reports","logged_export_files","logged_export_chunks",
        "max_elapsed_seconds","max_sampled_group_rss_bytes","max_wait4_rss_bytes")},sort_keys=True))

if __name__=="__main__":
    main()
