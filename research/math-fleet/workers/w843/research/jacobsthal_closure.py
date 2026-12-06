"""Measure the transitive local imports of each published Jacobsthal endpoint."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess
import sys

SOURCE = "adc7f1241b42e322a6451854ab7e4b4c146bf78a"
KERNEL_TARGET = "0df444a360eaa60ab8c11dca51a86af692955474"


def without_comments(source):
    # Mask nested comments, line comments and strings while retaining newlines.
    out, i, depth, quoted = [], 0, 0, False
    while i < len(source):
        c, pair = source[i], source[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1; out.append("  "); i += 2; continue
            if pair == "-/":
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " ")
        elif quoted:
            if c == "\\" and i+1 < len(source):
                out.append("  "); i += 2; continue
            if c == '"':
                quoted = False
            out.append("\n" if c == "\n" else " ")
        elif pair == "/-":
            depth = 1; out.append("  "); i += 2; continue
        elif pair == "--":
            end = source.find("\n",i)
            if end < 0: end = len(source)
            out.append(" "*(end-i)); i = end; continue
        elif c == '"':
            quoted = True; out.append(" ")
        else:
            out.append(c)
        i += 1
    if depth or quoted:
        raise ValueError("unclosed string or comment")
    return "".join(out)


def main():
    repo, out = map(Path, sys.argv[1:])
    actual = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"], text=True).strip()
    if actual != SOURCE:
        raise ValueError("unexpected source commit")
    tracked = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-r", "--name-only", "HEAD", "--", "lean"], text=True).splitlines()
    local_paths = {path[5:-5].replace("/", "."): path for path in tracked if path.endswith(".lean")}
    endpoints = ["OAI.NumberTheory.Jacobsthal.Conclusions."+x for x in ("QuadraticBound","IteratedLogBound")]
    cache = {}
    def scan(module):
        if module in cache: return cache[module]
        file = repo / local_paths[module]
        if file.is_file():
            raw = file.read_bytes()
        else:
            raw = subprocess.check_output(["git", "-C", str(repo), "show", "HEAD:" + local_paths[module]])
        code = without_comments(raw.decode())
        imports = []
        for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)",code):
            for name in match.group(1).split():
                if not re.fullmatch(r"[\w.]+",name): raise ValueError("unexpected import token "+name)
                imports.append(name)
        internal, external = [], []
        for name in imports:
            if name in local_paths: internal.append(name)
            elif name.startswith("OAI."): raise ValueError("unresolved internal module "+name)
            else: external.append(name)
        risks = {w:len(re.findall(r"\b"+w+r"\b",code)) for w in ("sorry","admit","axiom","native_decide","unsafe","allowUnsafeReducibility","sorryAx")}
        record = {"path":str(file.relative_to(repo)),"bytes":len(raw),
            "git_blob":sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "sha256":sha256(raw).hexdigest(),"local":internal,"external":external,
            "tokens":{key:val for key,val in risks.items() if val}}
        cache[module]=record
        return record
    results = {}
    for entry in endpoints:
        stack,done = [entry],set()
        while stack:
            item=stack.pop()
            if item in done:continue
            done.add(item)
            stack.extend(scan(item)["local"])
        sizes=sum(cache[name]["bytes"] for name in done)
        results[entry]={"modules":len(done),"source_bytes":sizes,"single_file_cap_bytes":524288,
            "external_imports":sorted({dep for n in done for dep in cache[n]["external"]}),
            "token_occurrences":{n:cache[n]["tokens"] for n in sorted(done) if cache[n]["tokens"]},
            "files":sorted(done)}
    out.mkdir()
    def save(name,obj):
        (out/name).write_text(json.dumps(obj,sort_keys=True,indent=2)+"\n",encoding="utf-8")
    save("modules.json",cache)
    save("closures.json",results)
    brief={n:{k:v for k,v in x.items() if k not in {"files","external_imports","token_occurrences"}} |
        {"external_imports":x["external_imports"],"token_occurrences":x["token_occurrences"]} for n,x in results.items()}
    brief["source"]=SOURCE;brief["target_mathlib"]=KERNEL_TARGET
    brief["scope"]="Source import reachability and literal token inventory. No proof compilation, dependency minimization or registered-step claim."
    save("summary.json",brief);print(json.dumps(brief,sort_keys=True),flush=True)


if __name__=="__main__":
    main()
