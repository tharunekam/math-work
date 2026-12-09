"""Reproduce the fixed-revision Erdős 1052 registered-signature search."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

REV = "42528211a260008d77f34ba3f93b0ca4f8bc0bbb"
TREE = "58275bab9622621fc316f1c0d850580d78ead018"
PREFIX = "reductions/Erdos1052.erdos_1052."
PARENT = "R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1"
TOWER = "R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H1.R1.H2.R1"
NUMBERS = {"specific_index": "369541363", "low_support_cutoff": "18128",
           "catalogue_anchor": "53791", "single_trillion": "1000000000000"}
HEADER = re.compile(r"^[ \t]*(?:(?:noncomputable|protected|private)\s+)*def[ \t]+(H\d+)\b", re.M)
NEXT_COMMAND = re.compile(r"^[ \t]*(?:(?:noncomputable|protected|private)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|end|namespace|open|set_option)\b", re.M)
OUTER = re.compile(r'''/-|--|"(?:\\.|[^"\\])*"''')
INNER = re.compile(r"/-|-/")


def strip_comments(text):
    """Mask nested Lean comments and strings while preserving tokens and line breaks."""
    out, start, pos = [], 0, 0
    while match := OUTER.search(text, pos):
        out.append(text[start:match.start()])
        token = match[0]
        if token == "/-":
            depth, stop = 1, match.end()
            while depth:
                delim = INNER.search(text, stop)
                if not delim:
                    raise ValueError("Unterminated block comment")
                depth += 1 if delim[0] == "/-" else -1
                stop = delim.end()
        elif token == "--":
            stop = text.find("\n", match.end())
            if stop < 0:
                stop = len(text)
        else:
            stop = match.end()
        out.append(" " + "\n" * text.count("\n", match.start(), stop))
        start = pos = stop
    out.append(text[start:])
    return "".join(out)


def git(repo, *args, **kwargs):
    return subprocess.check_output(["git", "-C", str(repo), *args], **kwargs)


def audit(repo, prefetch):
    if git(repo, "rev-parse", REV + "^{tree}", text=True).strip() != TREE:
        raise ValueError("Unexpected canonical tree")
    keys = {}
    for line in git(repo, "ls-tree", "-r", REV, "--", "reductions", "proofs", text=True).splitlines():
        meta, path = line.split("\t")
        if path.startswith((PREFIX, "proofs/Erdos1052.erdos_1052.")) and path.endswith(".lean"):
            keys[path] = meta.split()[-1]
    rows = [(path, obj) for path, obj in keys.items() if path.startswith(PREFIX)]
    if prefetch:
        # One pack request for the declared blobs in a partial clone. No refs or worktree are changed.
        git(repo, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--no-write-fetch-head",
            "--no-tags", "--no-auto-gc", "--recurse-submodules=no", "--filter=blob:none", "--stdin",
            "origin", input="".join(oid + "\n" for _,oid in rows), text=True)
    pats = {k:re.compile(r"(?<!\d)" + "_?".join(v) + r"(?!\d)") for k,v in NUMBERS.items()}
    pats["single_trillion"] = re.compile(pats["single_trillion"].pattern + r"|(?<!\d)10\s*\^\s*12(?!\d)|\btrillion\b", re.I)
    hits = {k:[] for k in pats}
    source_index_hits = []
    examples = {}
    count = total_bytes = 0
    signature_digest = hashlib.sha256()
    inventory_digest = hashlib.sha256()
    with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for path, oid in rows:
            inventory_digest.update(f"{oid}\t{path}\n".encode())
            proc.stdin.write((oid + "\n").encode())
            proc.stdin.flush()
            obj, kind, size = proc.stdout.readline().split()
            if obj.decode() != oid or kind != b"blob":
                raise ValueError(f"Missing input {oid}")
            data = proc.stdout.read(int(size))
            if proc.stdout.read(1) != b"\n":
                raise ValueError(f"Truncated {oid}")
            total_bytes += len(data)
            raw = data.decode()
            if pats["specific_index"].search(raw):
                source_index_hits.append(path)
            source = strip_comments(raw)
            base = path.removeprefix(PREFIX).removesuffix(".lean")
            for match in HEADER.finditer(source):
                end = NEXT_COMMAND.search(source, match.end())
                sig = " ".join(source[match.start():end.start() if end else None].split())
                name = base + "." + match[1]
                count += 1
                signature_digest.update(f"{name}\t{sig}\n".encode())
                for key, regex in pats.items():
                    if regex.search(sig):
                        hits[key].append(name)
                if base in (PARENT, TOWER):
                    target = "Erdos1052.erdos_1052." + name
                    examples[name] = dict(statement=sig, parent_path=path, parent_blob=oid,
                        direct_proof=keys.get("proofs/" + target + ".lean"),
                        child_reductions=[p for p in keys if re.fullmatch("reductions/" + re.escape(target) + r"\.R\d+\.lean", p)])
        proc.stdin.close()
        if proc.wait():
            raise ValueError("git cat-file failed")
    return {"commit": REV, "tree": TREE, "latest_commit_timestamp": git(repo,"show","-s","--format=%cI",REV,text=True).strip(),
            "reduction_files":len(rows), "distinct_reduction_blobs":len({oid for _,oid in rows}),
            "total_source_bytes":total_bytes, "h_definitions":count,
            "sorted_git_blob_and_path_sha256":inventory_digest.hexdigest(),
            "ordered_normalized_h_signature_sha256":signature_digest.hexdigest(),
            "raw_source_files_containing_369541363": source_index_hits,
            "direct_signature_hits":hits, "reviewed_examples":examples}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--prefetch", action="store_true", help="Fetch the fixed reduction blobs in one pack for a partial clone")
    args = parser.parse_args()
    print(json.dumps(audit(args.checkout, args.prefetch), indent=2, ensure_ascii=False))
