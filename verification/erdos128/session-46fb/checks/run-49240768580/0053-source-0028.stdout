#!/usr/bin/env python3
"""Bounded exact D2 leaf generation and semantic branch assembly.

Session sess-20261214-0605-46fb. Reuses the reviewed session46fb rational
encoder and independent Fraction matrix verifier without modifying either.
Original framework: W9061604/W160/W17/@AmfixXx/@sanchan. Compact semantics:
session82f0; dimension14: session1a4f. Generated Lean remains uncompiled.

Only an immutable Git-bound complete packet or a closed subtree of an
authenticated snapshot is accepted. Every subtree exports its full signed
seed-system premise. No SparseOn theorem is generated.
"""
from fractions import Fraction as Q
from hashlib import sha1, sha256
from pathlib import Path
import argparse
import gzip
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PREFIX = "verification/erdos128/session-46fb"
SESSION = "sess-20261214-0605-46fb"
EMITTER = PREFIX + "/independent/compact14-emitter/emit_leaf.py"
EMITTER_SHA = "1a71f4af557b6d5103e9949d9b34bc4f5233543373aa6b921fb48ea04c2e36d8"
VERIFIER = PREFIX + "/independent/exact-sos/verify_d2_sos.py"
VERIFIER_SHA = "2f126b2be3d590a544f4080c63866a77f21fd2a4a42039fbc93e94005c40bb9a"
PROFILE = "compact14_1a4f_054d3f13"
ASSEMBLE_SHA = "a39754736a99f558a17494bb6cc68f1dfd0dce11037367b80dc1ad9247e026fb"
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
NODE = re.compile(r"(leaf|node)-([0-9]{5,})\.json")
STEM = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,48}")
MAX_BYTES = 64 * 1024 * 1024
MAX_EXPANDED = 256 * 1024 * 1024
SOURCE_NAMES = ["rho_involutive", "rho_edges", "rho_selected", "rho_occupied", "rho_zero",
                "rho_five", "sum_rho", "heavy_rho", "imageRegion_rho", "independent_bound_rho",
                "edge_rho", "sparse_of_oriented"]
DOMAIN_NAMES = ["graphAdj_symm", "graphAdj_diag", "energy_eq_original", "independentSet_independent",
                "lin_boolIndicator", "heavyRow_lin", "orientationRow_lin", "independentSystem_holds",
                "baseSystem_holds", "sparse_oriented_of_checked_tree", "sparse_of_checked_tree",
                "sparse_oriented_of_core", "sparse_of_core"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def git_digest(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def decode(raw):
    def pairs(items):
        out = {}
        for k, v in items:
            require(k not in out, "duplicate JSON key: " + k)
            out[k] = v
        return out
    def constant(value):
        raise ValueError("nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)


def path_text(value):
    require(type(value) is str and re.fullmatch(r"[A-Za-z0-9_./-]+", value), "noncanonical path")
    require(all(x not in ("", ".", "..") for x in value.split("/")), "path traversal")
    require(value.startswith(PREFIX + "/"), "input must remain in owned evidence")
    return value


def git(repo, *args):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
    r = subprocess.run(["git", "-C", str(repo), *args], stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=120, env=env)
    require(r.returncode == 0, "read-only Git command failed: " + args[0])
    return r.stdout


def immutable_file(repo, commit, path, blob, expected):
    require(type(commit) is str and HEX40.fullmatch(commit), "immutable commit required")
    require(type(blob) is str and HEX40.fullmatch(blob), "exact Git blob required")
    require(type(expected) is str and HEX64.fullmatch(expected), "exact SHA256 required")
    path_text(path)
    row = git(repo, "ls-tree", "-z", commit, "--", path)
    require(row == ("100644 blob " + blob + "\t" + path + "\0").encode(), "committed file differs")
    size = git(repo, "cat-file", "-s", blob).decode().strip()
    require(size.isdecimal() and int(size) <= MAX_BYTES, "input size bound")
    raw = git(repo, "cat-file", "blob", blob)
    require(len(raw) == int(size) and git_digest(raw) == blob and digest(raw) == expected,
            "immutable input bytes differ")
    return raw


def load_pinned(repo, relative, expected, name):
    path = repo / relative
    raw = path.read_bytes()
    require(digest(raw) == expected, "pinned Python source changed: " + relative)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def archive_members(raw):
    require(len(raw) <= MAX_BYTES, "archive size bound")
    with gzip.GzipFile(fileobj=io.BytesIO(raw), mode="rb") as stream:
        expanded = stream.read(MAX_EXPANDED + 1)
    require(len(expanded) <= MAX_EXPANDED, "expanded archive size bound")
    members, last_end = {}, 0
    with tarfile.open(fileobj=io.BytesIO(expanded), mode="r:") as archive:
        for info in archive:
            require(len(members) < 10000, "archive member count bound")
            name = info.name
            require(re.fullmatch(r"block-[1-9][0-9]*-snapshot/(?:snapshot\.json|(?:leaf|node)-[0-9]{5,}\.json)", name),
                    "unexpected archive member")
            require(name not in members, "duplicate archive member")
            require(info.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and not info.issparse()
                    and not info.pax_headers, "ordinary archive files only")
            require(type(info.size) is int and 0 <= info.size <= 8 * 1024 * 1024, "member size bound")
            stream = archive.extractfile(info)
            require(stream is not None, "unreadable archive member")
            data = stream.read(info.size + 1)
            require(len(data) == info.size, "truncated member")
            members[name] = data
            last_end = max(last_end, info.offset_data + ((info.size + 511) // 512) * 512)
    require(not any(expanded[last_end:]), "nonzero trailing archive payload")
    roots = {name.split("/")[0] for name in members}
    require(len(roots) == 1, "one archive root required")
    root = roots.pop()
    return {name[len(root)+1:]: data for name, data in members.items()}


def snapshot_input(repo, cfg, v):
    required = {"kind", "source_commit", "archive_path", "archive_git_blob", "archive_sha256",
                "audit_path", "audit_git_blob", "audit_sha256", "root_record"}
    require(set(cfg) == required, "snapshot config fields differ")
    raw = immutable_file(repo, cfg["source_commit"], cfg["archive_path"],
                         cfg["archive_git_blob"], cfg["archive_sha256"])
    audit_raw = immutable_file(repo, cfg["source_commit"], cfg["audit_path"],
                               cfg["audit_git_blob"], cfg["audit_sha256"])
    members = archive_members(raw)
    require("snapshot.json" in members, "snapshot manifest missing")
    manifest_raw = members.pop("snapshot.json")
    manifest, audit = decode(manifest_raw), decode(audit_raw)
    require(manifest.get("schema") == "D2_IMMUTABLE_CACHE_SNAPSHOT_V1", "snapshot schema")
    v.check_binding(manifest, True)
    require(type(manifest.get("files")) is list and type(manifest.get("skipped")) is list, "snapshot inventory")
    require(audit.get("reviewer_sha256") == VERIFIER_SHA and audit.get("binding") == v.BINDING,
            "auditor identity or domain differs")
    require(audit.get("status") in ("partial_exact_pass_with_open_frontier", "complete_oriented_domain_exact_pass"),
            "snapshot exact audit did not pass")
    require(audit.get("snapshot_sha256") == digest(manifest_raw)
            and audit.get("snapshot_files") == manifest["files"] and audit.get("domain") == v.DOMAIN,
            "audit does not bind this exact snapshot")
    by_path, by_name, ids, listed = {}, {}, set(), set()
    for entry in manifest["files"]:
        require(type(entry) is dict and set(entry) == {"name", "bytes", "sha256", "original_path"}, "snapshot entry fields")
        name = entry["name"]
        require(type(entry["original_path"]) is str and entry["original_path"].endswith("/" + name),
                "snapshot original-path label differs")
        match = NODE.fullmatch(name) if type(name) is str else None
        require(match is not None and name not in listed and name in members, "snapshot filename")
        data = members[name]
        require(type(entry["bytes"]) is int and entry["bytes"] == len(data)
                and entry["sha256"] == digest(data), "snapshot member hash mismatch")
        record = decode(data)
        v.check_binding(record, True)
        path = v.signed_path(record.get("path"))
        require(type(record.get("depth")) is int and record["depth"] == len(path), "record depth differs")
        number = record.get("node")
        require(type(number) is int and number > 0 and number == int(match[2]) and number not in ids,
                "record identifier differs")
        require(path not in by_path, "duplicate signed path")
        require(("tree" in record) != ("split" in record), "record constructor ambiguity")
        require((match[1] == "leaf") == ("tree" in record), "filename constructor mismatch")
        if "tree" in record:
            require(type(record["tree"]) is list and len(record["tree"]) == 2
                    and record["tree"][0] == "q", "snapshot cache must contain q leaves")
        else:
            v.split_row(record["split"])
        listed.add(name); ids.add(number)
        by_path[path] = (name, record); by_name[name] = path
    require(listed == set(members), "unlisted archive member")
    require(() in by_path, "snapshot root missing")
    visited, frontier = set(), []
    def reach(path):
        if path not in by_path:
            frontier.append(v.encoded_path(path)); return
        require(path not in visited, "repeated snapshot ancestry")
        visited.add(path)
        record = by_path[path][1]
        if "split" in record:
            a, b = v.split_row(record["split"])
            reach(path + ((a,b),)); reach(path + ((tuple(-x for x in a),-b),))
    reach(())
    require(visited == set(by_path), "orphan snapshot record")
    require(frontier == audit.get("open_frontier") and len(by_path) == audit.get("cache_records"),
            "snapshot coverage differs from its authenticated audit")
    require(cfg["root_record"] in by_name, "selected subtree root is absent")
    seed = by_name[cfg["root_record"]]
    seed_steps = []
    for depth, signed in enumerate(seed):
        ancestor = by_path[seed[:depth]][1]
        require("split" in ancestor, "seed ancestry is not a split")
        a,b = v.split_row(ancestor["split"])
        sign = 1 if signed == (a,b) else -1
        require(signed == (tuple(sign*x for x in a),sign*b), "seed sign differs from ancestor")
        seed_steps.append([list(a),str(b),sign])
    selected = []
    def closed(path):
        require(path in by_path, "selected subtree contains an open frontier")
        name, record = by_path[path]
        selected.append((name, members[name]))
        if "tree" in record:
            return record["tree"]
        a,b = v.split_row(record["split"])
        return ["b",list(a),str(b),closed(path+((a,b),)),
                closed(path+((tuple(-x for x in a),-b),))]
    tree = closed(seed)
    evidence = {"input_kind":"authenticated_snapshot_closed_subtree",
                "input_binding":cfg, "snapshot_sha256":digest(manifest_raw), "seed_steps":seed_steps,
                "snapshot_records":len(by_path), "snapshot_open_frontier":len(frontier),
                "selected_records":[{"name":n,"sha256":digest(b)} for n,b in selected]}
    return seed, tree, evidence, {n:b for n,b in selected}


def packet_input(repo, cfg, v, limit):
    require(set(cfg) == {"kind","source_commit","packet_path","packet_git_blob","packet_sha256"},
            "complete packet config fields differ")
    raw = immutable_file(repo,cfg["source_commit"],cfg["packet_path"],cfg["packet_git_blob"],cfg["packet_sha256"])
    packet = decode(raw)
    # Bound work before the independent exact replay; this is not an acceptance check.
    tree_shape(packet.get("tree"),(),v,limit)
    # verify_packet rejects conditional headers and requires both children everywhere.
    report = v.verify_packet(packet)
    require(report["oriented_domain_covered"] is True and not report["open_frontier"], "incomplete packet")
    return (), packet["tree"], {"input_kind":"fully_replayed_complete_packet","input_binding":cfg,
                               "packet_exact_report":report, "seed_steps":[]}, {"complete-packet.json":raw}


def tree_shape(tree, seed, v, limit):
    leaves, branches = [], []
    def visit(node, path):
        require(len(path) <= 128, "tree depth bound")
        require(type(node) is list and node, "tree node")
        if node[0] == "b":
            require(len(node) == 5, "branch must have two children")
            a,b = v.split_row([node[1],node[2]])
            left = visit(node[3],path+((a,b),))
            right = visit(node[4],path+((tuple(-x for x in a),-b),))
            info = {"kind":"branch","id":len(branches),"path":path,"split":(a,b),"left":left,"right":right}
            branches.append(info)
        else:
            require(node[0] in ("q","r"), "unsupported leaf constructor")
            require(len(leaves) < limit, "bounded leaf limit exceeded")
            info = {"kind":"leaf","id":len(leaves),"path":path,"node":node}
            leaves.append(info)
        return info
    root = visit(tree,seed)
    return root, leaves, branches


def header(module, imports):
    return [*(f"import {x}" for x in imports), "",
            "/- Generated exact D2 semantic candidate; not yet Lean checked.",
            "Session sess-20261214-0605-46fb. Original method W9061604/W160/W17;",
            "Compact semantics session82f0, dimension14 session1a4f.",
            "Every signed seed premise remains explicit. -/",
            "set_option autoImplicit false", "", f"namespace {module}", "",
            "open E128Session1a4f.Compact"]


def append_expr(parent, split, sign, e):
    require(sign in (-1,1), "append sign")
    row = e.scale_rows([split])[0][0]
    normal = e.tab(e.z(x) for x in row["row"])
    if sign < 0:
        normal = "fun i => -((" + normal + ") i)"
    return "(" + parent + ".append (" + normal + ") " + e.z(sign*row["beta"]) + ")"


def assign_systems(info, parent, e):
    info["system"] = parent
    if info["kind"] == "branch":
        assign_systems(info["left"],append_expr(parent,info["split"],1,e),e)
        assign_systems(info["right"],append_expr(parent,info["split"],-1,e),e)


def emit_common(module, seed, seed_steps, e):
    require(len(seed_steps) == len(seed), "seed-step count")
    system = "E128Session46fb.D2Domain.baseSystem"
    for signed, (normal, beta, sign) in zip(seed,seed_steps):
        split = (e.vec(normal),e.frac(beta))
        require(signed == (tuple(sign*x for x in split[0]),sign*split[1]), "seed-step semantics")
        system = append_expr(system,split,sign,e)
    lines = header(module, ["E128Session46fb.D2Domain","E128Session46fb.D2Assemble"])
    lines += ["", "universe u",
              "def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i", "",
              "def emittedAdj : IMat := " + e.table(e.adjacency()), "",
              "set_option maxHeartbeats 2000000 in", "set_option maxRecDepth 16000 in",
              "theorem adjacency_match : ∀ i j : Fin 14,",
              "    emittedAdj i j = E128Session46fb.D2Domain.graph.adj i j := by",
              "  decide +kernel", "",
              f"def seedSystem : LinearSystem {23+len(seed)} := " + system, "",
              f"end {module}", ""]
    return "\n".join(lines)


def emit_leaf(module, common, seed, info, data, e):
    r = len(data["rows"])
    lines = header(module, [common]) + [f"open {common}", "",
              f"def system : LinearSystem {r} := " + info["system"], "",
              f"def literalSystem : LinearSystem {r} :=",
              "  { row := " + e.table(x["row"] for x in data["rows"]),
              "    beta := " + e.tab(e.z(x["beta"]) for x in data["rows"]) + " }", ""]
    for part_name, field in (("rows_match","row"),("betas_match","beta")):
        lines += ["set_option maxHeartbeats 4000000 in", "set_option maxRecDepth 100000 in"]
        if field == "row":
            lines += [f"theorem {part_name} : ∀ (k : Fin {r}) (i : Fin 14),",
                      "    literalSystem.row k i = system.row k i := by", "  decide +kernel", ""]
        else:
            lines += [f"theorem {part_name} : ∀ k : Fin {r},",
                      "    literalSystem.beta k = system.beta k := by", "  decide +kernel", ""]
    lines += ["theorem system_match : literalSystem = system :=",
              "  E128Session46fb.D2Assemble.system_ext _ _ rows_match betas_match", ""]
    for k,h in enumerate(data["halves"]):
        for part in ("low","high"):
            d = h[part]
            lines += [f"def {part}{k} : Dual {r} :=",f"  {{ den := {d['den']}",
                      f"    massCoeff := {e.z(d['mass'])}",f"    terms := {len(d['terms'])}",
                      "    row := "+e.tab(i for i,q in d["terms"]),
                      "    coeff := "+e.tab(q for i,q in d["terms"])+" }",""]
    lines += [f"def certificate : Leaf {r} :=",f"  {{ den := {data['den']}",
              f"    productCount := {len(data['products'])}",
              "    products := "+e.tab(f"⟨{i}, {j}, {q}⟩" for i,j,q in data["products"]),
              f"    squareCount := {len(data['squares'])}",
              "    squares := "+e.tab("⟨"+e.tab(e.z(x) for x in a)+f", {q}⟩" for a,q in data["squares"]),
              f"    halfCount := {len(data['halves'])}",
              "    halves := "+e.tab(f"⟨⟨{h['mask']}, {h['pivot']}⟩, {h['weight']}, low{k}, high{k}⟩"
                                  for k,h in enumerate(data["halves"]))+" }","",
              "set_option maxHeartbeats 8000000 in","set_option maxRecDepth 100000 in",
              "theorem literal_checked : CheckLeaf literalSystem E128Session46fb.D2Domain.graph certificate := by",
              "  decide +kernel","",
              "theorem checked : CheckLeaf system E128Session46fb.D2Domain.graph certificate := by",
              "  rw [← system_match]", "  exact literal_checked", "",
              "theorem sound : ∀ w : W, (∀ i, 0 ≤ w i) → system.Holds w →",
              "    Good E128Session46fb.D2Domain.graph w :=",
              "  leaf_sound system E128Session46fb.D2Domain.graph certificate checked", "",
              f"end {module}", ""]
    return "\n".join(lines)


def emit_groups(stem, common, seed, branches, group_size, e):
    files = {}
    for info in branches:
        info["module"] = stem + f"Group{info['id']//group_size:04d}"
        info["theorem"] = info["module"] + f".node{info['id']:05d}"
    for index in range((len(branches)+group_size-1)//group_size):
        batch = branches[index*group_size:(index+1)*group_size]
        module = stem + f"Group{index:04d}"
        imports = {common}
        for info in batch:
            for child in (info["left"],info["right"]):
                if child["module"] != module:
                    imports.add(child["module"])
        lines = header(module, sorted(imports)) + [f"open {common}",""]
        for info in batch:
            row = e.scale_rows([info["split"]])[0][0]
            system = info["system"]
            lines += [f"theorem node{info['id']:05d} : ∀ w : W, (∀ i, 0 ≤ w i) →",
                      f"    {system}.Holds w → Good E128Session46fb.D2Domain.graph w :=",
                      "  E128Session46fb.D2Assemble.split_sound",
                      f"    {system} ({e.tab(e.z(x) for x in row['row'])}) {e.z(row['beta'])}",
                      "    E128Session46fb.D2Domain.graph",
                      "    "+info["left"]["theorem"]+" "+info["right"]["theorem"],""]
        lines += [f"end {module}",""]
        files[module] = "\n".join(lines)
    return files


def emit_contract(common, root, seed, e):
    rows = e.scale_rows(e.base_rows()+list(seed))[0]
    r = len(rows)
    lines = [f"import {root}", "", "set_option autoImplicit false",
             "namespace E128Expected46fb", "open scoped BigOperators", "universe u",
             "def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i", "",
             f"def expectedRows : Fin {r} → Fin 14 → ℤ := "+e.table(x["row"] for x in rows),
             f"def expectedBeta : Fin {r} → ℤ := "+e.tab(e.z(x["beta"]) for x in rows), "",
             "theorem bulk_adjacency_literal : ∀ i j : Fin 14,",
             f"    {common}.emittedAdj i j =",
             "      if W9061604VegaDonors.donorRel true i j then 1 else 0 :=",
             f"  {common}.adjacency_match", "",
             "set_option maxHeartbeats 4000000 in", "set_option maxRecDepth 100000 in",
             f"theorem bulk_seed_rows_literal : ∀ (k : Fin {r}) (i : Fin 14),",
             f"    {common}.seedSystem.row k i = expectedRows k i := by", "  decide +kernel", "",
             "set_option maxHeartbeats 4000000 in", "set_option maxRecDepth 100000 in",
             f"theorem bulk_seed_beta_literal : ∀ k : Fin {r},",
             f"    {common}.seedSystem.beta k = expectedBeta k := by", "  decide +kernel", "",
             "/-- The full seed path remains in the exact row premise. No closed donor is asserted. -/",
             "theorem bulk_conditional_core_literal (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)",
             f"    (hs : ∀ k : Fin {r}, 0 ≤ ∑ i : Fin 14,",
             "      (((40 * expectedRows k i - expectedBeta k : ℤ) : ℝ) * w i)) :",
             "    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧",
             "      (∑ i, t i) = (∑ i, w i) / 2 ∧",
             "      W160Interpolation.edge (W9061604VegaDonors.donorRel true) t t ≤",
             "        (∑ i, w i)^2 / 25 := by",
             f"  have hsys : {common}.seedSystem.Holds w := by",
             "    intro k", "    change 0 ≤ ∑ i : Fin 14,",
             f"      (((40 * {common}.seedSystem.row k i -",
             f"        {common}.seedSystem.beta k : ℤ) : ℝ) * w i)",
             "    simpa only [bulk_seed_rows_literal, bulk_seed_beta_literal] using hs k",
             f"  obtain ⟨t, ht, hm, he⟩ := {root}.core w hw hsys",
             "  refine ⟨t, ht, hm, ?_⟩",
             "  rw [E128Session46fb.D2Domain.energy_eq_original] at he", "  exact he", "",
             "end E128Expected46fb", ""]
    return "\n".join(lines)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository", type=Path, required=True)
    cli.add_argument("--config", type=Path, required=True)
    cli.add_argument("--config-sha256", required=True)
    cli.add_argument("--stem", required=True)
    cli.add_argument("--output", type=Path, required=True)
    cli.add_argument("--max-leaves", type=int, default=8)
    cli.add_argument("--group-branches", type=int, default=8)
    args = cli.parse_args()
    require(STEM.fullmatch(args.stem), "one owned module stem required")
    require(1 <= args.max_leaves <= 4096 and 1 <= args.group_branches <= 32, "bounded generation limits")
    output = args.output.resolve()
    require(output.is_relative_to(HERE) and not output.exists(), "new owned output directory required")
    repo = args.repository.resolve()
    config_raw = args.config.read_bytes()
    require(HEX64.fullmatch(args.config_sha256) and digest(config_raw) == args.config_sha256, "config hash")
    cfg = decode(config_raw)
    require(type(cfg) is dict and cfg.get("kind") in ("snapshot","packet"), "input config kind")
    e = load_pinned(repo,EMITTER,EMITTER_SHA,"reviewed_d2_encoder")
    v = load_pinned(repo,VERIFIER,VERIFIER_SHA,"independent_d2_matrix")
    source_bindings = v.source_snapshots()
    require(e.DOMAIN == v.DOMAIN and e.BASELINE_BINDING == v.BINDING
            and e.BASELINE_SOURCES == v.SOURCE_HASHES and e.base_rows() == v.base_rows(),
            "encoder/checker domain mismatch")
    seed, tree, evidence, inputs = snapshot_input(repo,cfg,v) if cfg["kind"] == "snapshot" else packet_input(repo,cfg,v,args.max_leaves)
    root_node, leaves, branches = tree_shape(tree,seed,v,args.max_leaves)
    print(canonical({"phase":"closed_subtree_selected","seed_depth":len(seed),
                     "leaves":len(leaves),"branches":len(branches)}),flush=True)
    checked_leaves = []
    split_count = v.check_tree(tree,v.base_rows()+list(seed),seed,checked_leaves)
    require(len(checked_leaves) == len(leaves) and split_count == len(branches), "exact replay coverage changed")
    stem = "E128Session46fb." + args.stem
    common, root = stem+"Common", stem+"Root"
    assign_systems(root_node,common+".seedSystem",e)
    sources = {common:emit_common(common,seed,evidence["seed_steps"],e)}
    integer_data = []
    names = [common+".adjacency_match"]
    for info in leaves:
        module = stem + f"Leaf{info['id']:04d}"
        info["module"], info["theorem"] = module, module+".sound"
        data = e.encode_leaf(info["node"],e.base_rows()+list(info["path"]),e.adjacency())
        require(data["original_rows"] == [[list(a),str(b)] for a,b in e.base_rows()+list(info["path"])],
                "encoded full signed path changed")
        integer_data.append(data)
        if len(integer_data) % 32 == 0:
            print(canonical({"phase":"exact_integer_leaves_encoded","leaves":len(integer_data)}),flush=True)
        sources[module] = emit_leaf(module,common,seed,info,data,e)
        names += [module+"."+x for x in ("rows_match","betas_match","system_match","literal_checked","checked","sound")]
    sources.update(emit_groups(stem,common,seed,branches,args.group_branches,e))
    names += [x["theorem"] for x in branches]
    root_lines = header(root,[root_node["module"]]) + ["",
                  f"theorem core : ∀ w : W, (∀ i, 0 ≤ w i) → {common}.seedSystem.Holds w →",
                  "    Good E128Session46fb.D2Domain.graph w :=", "  "+root_node["theorem"], "",
                  f"end {root}",""]
    sources[root] = "\n".join(root_lines); names.append(root+".core")
    contract = emit_contract(common,root,seed,e)
    require(all(len(text.encode()) <= 524288 for text in sources.values())
            and len(contract.encode()) <= 524288 and sum(len(x.encode()) for x in sources.values()) <= MAX_BYTES,
            "generated module or total source byte bound")
    output.mkdir(parents=True)
    def save(relative, raw):
        path = output/relative
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(raw if type(raw) is bytes else raw.encode())
    save("input-config.json",config_raw)
    for name,raw in inputs.items():
        save("inputs/"+name,raw)
    for index,data in enumerate(integer_data):
        save(f"integer-data/leaf-{index:04d}.json",json.dumps(data,indent=2,sort_keys=True)+"\n")
    module_records = []
    for module,text in sources.items():
        target = "lemmas/"+module.replace(".","/")+".lean"
        save("generated/"+target,text)
        module_records.append({"module":module,"path":target,"sha256":digest(text.encode()),"bytes":len(text.encode())})
    contract_target = PREFIX+"/harness/contracts/"+args.stem.lower()+"-bulk.lean"
    save("generated/"+contract_target,contract)
    shared_modules = [{"module":"E128Session46fb."+name,"path":"lemmas/E128Session46fb/"+name+".lean"}
                      for name in ("Reflection","D2Domain","D2Assemble")]
    shared_names = ["E128Session46fb.Reflection."+x for x in SOURCE_NAMES]
    shared_names += ["E128Session46fb.D2Domain."+x for x in DOMAIN_NAMES]
    shared_names += ["E128Session46fb.D2Assemble.system_ext","E128Session46fb.D2Assemble.split_sound"]
    contract_names = ["E128Expected46fb."+x for x in ("bulk_adjacency_literal","bulk_seed_rows_literal",
                                                   "bulk_seed_beta_literal","bulk_conditional_core_literal")]
    target_output = PREFIX + "/independent/compact14-bulk/" + output.relative_to(HERE).as_posix()
    data_paths = [target_output + "/input-config.json", target_output + "/generation-receipt.json",
                  PREFIX + "/independent/compact14-bulk/generate_bulk.py", EMITTER, VERIFIER]
    data_paths += [target_output + "/inputs/" + name for name in inputs]
    data_paths += [target_output + f"/integer-data/leaf-{i:04d}.json" for i in range(len(integer_data))]
    data_paths += [PREFIX + "/independent/exact-sos/source-snapshot/" + x["name"] for x in source_bindings]
    data_paths += [cfg["archive_path"],cfg["audit_path"]] if cfg["kind"] == "snapshot" else [cfg["packet_path"]]
    spec = {"schema_version":1,"mode":"support_lemma","dependency_profile":PROFILE,
            "scope":"Exact signed-seed semantic subtree core; no SparseOn theorem or complete D2 acceptance.",
            "modules":shared_modules+[{"module":x["module"],"path":x["path"]} for x in module_records],
            "theorems":shared_names+names,"contract_path":contract_target,"contract_imports":[root],
            "contract_theorems":contract_names,"data":sorted(set(data_paths)),
            "compile_timeout_seconds":1200,"kernel_timeout_seconds":900,"total_timeout_seconds":14400}
    save("support-spec.json",json.dumps(spec,indent=2)+"\n")
    report = {"schema_version":1,"session_id":SESSION,
              "status":"EXACT_CLOSED_SUBTREE_SOURCE_EMITTED_NOT_LEAN_CHECKED",
              "scope":"conditional_signed_seed_core" if seed else "complete_oriented_core_candidate",
              "seed_path":v.encoded_path(seed),"seed_steps":evidence["seed_steps"],"seed_depth":len(seed),"base_rows":23,
              "domain":v.DOMAIN,"domain_binding":v.BINDING,"input_evidence":evidence,
              "config_sha256":args.config_sha256,"generator_sha256":digest(Path(__file__).read_bytes()),
              "reviewed_encoder_sha256":EMITTER_SHA,"independent_verifier_sha256":VERIFIER_SHA,
              "search_source_bindings":source_bindings,"required_assemble_sha256":ASSEMBLE_SHA,
              "replayed_subtree_totals":v.totals(checked_leaves),"split_nodes":split_count,
              "generated_modules":module_records,"root_core":root+".core",
              "root_system":common+".seedSystem","branch_group_limit":args.group_branches,
              "contract_path":contract_target,"contract_sha256":digest(contract.encode()),
              "own_theorems":names,"contract_theorems":contract_names,
              "source_gate_run":False,"Lean_acceptance":False,"full_D2_donor_proved":False,
              "registered_stock_verdict":None}
    save("generation-receipt.json",json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(canonical({"status":report["status"],"output":str(output),"seed_depth":len(seed),
                     "leaves":len(leaves),"branches":len(branches),"generated_modules":len(sources),
                     "Lean_acceptance":False,"full_D2_donor_proved":False}))


if __name__ == "__main__":
    main()
