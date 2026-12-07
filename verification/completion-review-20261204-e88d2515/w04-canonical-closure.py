"""Compute an upper bound on compositional proofs from a canonical Git tree."""
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

repo, base, destination = sys.argv[1:]
root = "Erdos1052.erdos_1052"
target = root + ".R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3"
scope = [target]
while scope[-1] != root:
    scope.append(scope[-1].rsplit(".R", 1)[0])
def git(*args):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", repo, *args])
def declaration(node):
    if node == root:
        return "type_of% @" + root
    reduction, hypothesis = node.rsplit(".", 1)
    return "OMA.R_" + reduction.replace(".", "_") + "." + hypothesis
code = ast.parse(git("show", base + ":tools/lint.py"))
comment_parser = next(node for node in code.body if isinstance(node, ast.FunctionDef) and node.name == "strip_comments")
bindings = {"re": re, "errors": []}
exec(compile(ast.Module(body=[comment_parser], type_ignores=[]), "upstream_lint", "exec"), bindings)
proofs, reductions = {}, {}
for line in git("ls-tree", "-r", base, "--", "reductions", "proofs").decode().splitlines():
    metadata, path = line.split("\t")
    directory, filename = path.split("/", 1)
    node = filename.removesuffix(".lean")
    if filename.endswith(".lean") and (node == root or node.startswith(root + ".")):
        (proofs if directory == "proofs" else reductions)[node] = metadata.split()[2]

git_batch = subprocess.Popen(["git", "--no-lazy-fetch", "-C", repo, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
rules, errors = {}, {}
inventory = hashlib.sha256()
for node, oid in sorted(reductions.items()):
    git_batch.stdin.write((oid + "\n").encode())
    git_batch.stdin.flush()
    header = git_batch.stdout.readline().split()
    children = ()
    if len(header) != 3:
        errors[node] = "missing Git blob"
    else:
        assert header[0].decode() == oid and header[1] == b"blob"
        raw = git_batch.stdout.read(int(header[2]))
        assert git_batch.stdout.read(1) == b"\n"
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == oid
        clean = bindings["strip_comments"](raw.decode())
        parent = node.rsplit(".", 1)[0]
        children = tuple(sorted({int(i) for i in re.findall(r"\bdef\s+H(\d+)\s*:\s*Prop\s*:=", clean)}))
        chain = r"\s*→\s*".join([*["H" + str(i) for i in children], re.escape(declaration(parent))])
        count = len(re.findall(r"\btheorem\s+main\s*:\s*" + chain + r"\s*:=", clean))
        if bindings["errors"] or count != 1 or children != tuple(range(1, len(children)+1)) or not 2 <= len(children) <= 4:
            errors[node] = {"observed_arity": children, "matching_declarations": count}
            bindings["errors"].clear()
            children = ()
    # Unavailable or unrecognized modules are granted success without any prerequisites.
    # Every existing proof path is presumed successful, irrespective of its polarity.
    rules[node] = children
    inventory.update((node+" "+oid+" "+str(children)+"\n").encode())
git_batch.stdin.close()
assert git_batch.wait() == 0
known = set(proofs)
for node in sorted(rules, key=lambda n: (-n.count("."), n)):
    if all(node + ".H" + str(i) in known for i in rules[node]):
        known.add(node.rsplit(".", 1)[0])
result = {"canonical":base,"target":target,"method":"Trace all canonical reductions, authenticate Git blobs, parse stock Lean declaration arity and exact parent type. Treat every proof path as a successful proof and every unparsable reduction as automatically satisfied. Compute bottom-up closure.", "proof_path_count":len(proofs),"reduction_count":len(reductions),"unknown_reductions":errors, "arity_histogram":dict(Counter(map(len, rules.values()))),"rule_inventory_sha256":inventory.hexdigest(),"scoped_nodes":{node:{"direct_proof":node in proofs,"composable_in_upper_bound":node in known} for node in scope}}
Path(destination).write_text(json.dumps(result,indent=2)+"\n")
print(result["proof_path_count"],result["reduction_count"],len(errors), result["arity_histogram"],result["scoped_nodes"])
