"""Compile the 124 physical suffix-rank-12 subtrees and require their kernel dependencies to match the stock policy."""
import hashlib,json,os,pathlib,re,subprocess,sys,time
sys.stdout.reconfigure(encoding="utf-8")
base=pathlib.Path(__file__).resolve().parent
out=pathlib.Path("rank12-receipts").resolve();out.mkdir(exist_ok=True)
kernel=pathlib.Path(os.environ["E142_NATIVE"]).resolve()
version=subprocess.check_output([str(kernel),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
spec=json.loads((base/"partition.json").read_bytes())
groups={str(g["id"]):g["entries"] for g in spec["groups"]}
allowed={"propext","Classical.choice","Quot.sound"};ns="OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank12."
def compile_module(name,checks,timeout,source=None):
    p=base/(name+".lean")
    if source is None: source=subprocess.check_output(["git","cat-file","blob","HEAD:"+p.relative_to(pathlib.Path.cwd()).as_posix()])
    path=out/p.name;path.write_bytes(source)
    cmd=[str(kernel),"-j1","-M4096","-o",name+".olean",path.name];started=time.monotonic()
    with (out/(name+".log")).open("wb") as stream:
        try:status=subprocess.run(cmd,cwd=out,env=dict(os.environ,LEAN_PATH=str(out)),stdout=stream,stderr=subprocess.STDOUT,timeout=timeout).returncode
        except subprocess.TimeoutExpired:status=124
    output=(out/(name+".log")).read_bytes();s=output.decode(errors="replace");deps={}
    for decl in checks:
        m=re.findall("^'"+re.escape(decl)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s,re.M)
        if len(m)==1:deps[decl]=[x.strip() for x in m[0].split(",") if x.strip()]
    ok=status==0 and set(deps)==set(checks) and all(set(x)<=allowed for x in deps.values())
    record={"name":name,"accepted":ok,"version":version,"command":cmd,"exit":status,"seconds":round(time.monotonic()-started,3),"input_sha256":hashlib.sha256(source).hexdigest(),"stdout_sha256":hashlib.sha256(output).hexdigest(),"axioms":deps}
    if ok:record["olean"]=hashlib.sha256((out/(name+".olean")).read_bytes()).hexdigest()
    else:print("RANK12_REAL_DIAGNOSTIC",name,"\n"+s[:8500],flush=True)
    (out/(name+".json")).write_text(json.dumps(record,indent=2)+"\n")
    print("RANK12_PREFIX_VERDICT",json.dumps(record),flush=True)
    return ok
def restore(kind):
    for src in pathlib.Path(kind).rglob("*.olean"):
        dst=out/src.name;raw=src.read_bytes()
        receipt=list(pathlib.Path(kind).rglob(src.stem+".json"))
        assert len(receipt)==1 and json.loads(receipt[0].read_bytes())["olean"]==hashlib.sha256(raw).hexdigest()
        assert not dst.exists() or dst.read_bytes()==raw
        dst.write_bytes(raw)
        (out/(src.stem+'.json')).write_bytes(receipt[0].read_bytes())
mode = sys.argv[1]
if mode=="base":
    restore("reusable-artifact")
    expected = {"DescendingOpen":"88c2c7673a4edc2d9db9cc7bccfd5dc34e6df751389f4c038eaa8da1910b82e8","PackedRank13":"75732e54bf290a95565d6cc326531d330fc98895e46126dcba5d23502840b155"}
    for name,digest in expected.items():
        assert hashlib.sha256((out/(name+".olean")).read_bytes()).hexdigest()==digest
    helper=(base/"PackedRank12.lean").read_bytes()+("\n#print axioms "+ns+"join\n").encode()
    assert compile_module("PackedRank12",[ns+"join"],360,helper)
elif mode=="group":
    restore("base-artifact")
    group=sys.argv[2];name="Frontier"+group
    source=(base/(name+".lean")).read_text(encoding="utf-8")
    header,body=source.split("set_option maxRecDepth",1)
    body="set_option maxRecDepth"+body
    body,ending=body.rsplit("\nend ",1)
    chunks=re.findall(r"set_option maxRecDepth [\s\S]*?#print axioms cut(\d+)(?=\s|$)",body)
    pieces=re.findall(r"(set_option maxRecDepth [\s\S]*?#print axioms cut\d+)(?=\s|$)",body)
    assert list(map(int,chunks))==groups[group] and len(chunks)==len(pieces)
    accepted=[]
    for tag,chunk in zip(chunks,pieces):
        text=header+chunk+"\nend "+ending
        accepted.append(compile_module("Cut"+tag,[ns+"cut"+tag],1800,text.encode()))
    assert all(accepted)
    imports="".join("import Cut"+t+"\n" for t in chunks)
    assert compile_module(name,[],300,imports.encode())
elif mode=="recover-group":
    restore("base-artifact")
    group = sys.argv[2]
    indices = groups[group]
    blueprint = json.loads((base / "repair-partition.json").read_bytes())
    original = (base / ("Frontier" + group + ".lean")).read_text(encoding="utf-8")
    header, body = original.split("set_option maxRecDepth", 1)
    body, ending = ("set_option maxRecDepth" + body).rsplit("\nend ", 1)
    pieces = re.findall(r"(set_option maxRecDepth [\s\S]*?#print axioms cut(\d+))(?=\s|$)", body)
    assert [int(tag) for _, tag in pieces] == indices
    work = pathlib.Path("original-group")
    namespace = ns[:-1]
    decl_options = "set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n"
    math_header = "\nnamespace " + namespace + "\nopen OMA.Erdos142P23Suffix.Erdos142Interval90.LeftTwentyThree\n\n"
    closed = "\nend " + namespace + "\n"
    def signature(node):
        word, n, k = node["word"], node["n"], node["k"]
        return f"choose 22 front {n} {k} {word} (nextBoard {word}) = true"
    def restore_cut(name, chunk):
        saved = list(work.rglob(name + ".json"))
        assert len(saved) == 1, "original experiment has no explicit verdict for " + name
        raw = json.loads(saved[0].read_bytes())
        expected = (header + chunk + "\nend " + ending).encode()
        assert raw["name"] == name and raw["input_sha256"] == hashlib.sha256(expected).hexdigest()
        if not raw["accepted"]:
            assert raw["exit"] != 0
            return False
        d = ns + "cut" + name[3:]
        assert raw["exit"] == 0 and set(raw["axioms"]) == {d} and set(raw["axioms"][d]) <= allowed
        compiled = list(work.rglob(name + ".olean"))
        assert len(compiled) == 1
        b = compiled[0].read_bytes()
        assert raw["olean"] == hashlib.sha256(b).hexdigest()
        (out / (name + ".olean")).write_bytes(b)
        (out / (name + ".json")).write_bytes(saved[0].read_bytes())
        (out / (name + ".lean")).write_bytes(expected)
        return True
    stats = {"reused_originals": [], "repaired": []}
    for chunk, tag in pieces:
        cut = "Cut" + tag
        if restore_cut(cut, chunk):
            stats["reused_originals"].append(cut)
            continue
        decomposition = blueprint[int(tag)]
        assert decomposition["index"] == int(tag)
        base_node = spec["partition"][int(tag)]
        leaves, joins = decomposition["pieces"], decomposition["joins"]
        key = decomposition["key"]
        prefix = "Refined" + tag + "Node"
        def subname(ref):
            if "leaf" in ref:
                return "aux" + tag + "Leaf" + str(ref["leaf"])
            return "aux" + tag + "Join" + str(ref["join"])
        imports = []
        for node in leaves:
            idx = node["index"]
            assert 0 < node["calls"] <= 4300
            name = prefix + str(idx)
            declaration = subname({"leaf": idx})
            source = "import PackedRank12\n" + math_header + decl_options
            source += "theorem " + declaration + " : " + signature(node) + " := by decide +kernel\n"
            source += "#print axioms " + declaration + "\n" + closed
            assert compile_module(name, [ns + declaration], 360, source.encode())
            imports.append("import " + name + "\n")
        terms = []
        for j, node in enumerate(joins):
            n, k, w = node["n"], node["k"], node["word"]
            left = subname(node["left"])
            right = node["right"]
            positive = "fun _ => " + subname(right) if right is not None else (
                f"fun h => False.elim ((by decide +kernel : (nextBoard {w}).testBit {21+n} ≠ true) h)")
            terms.append(decl_options + "theorem " + subname({"join": j}) + " : " + signature(node)
                         + f" := by\n  apply join {n-1} {k-1} {w}\n  · exact {left}\n  · exact {positive}\n\n")
        fixed_root = leaves[key["leaf"]] if "leaf" in key else joins[key["join"]]
        assert signature(fixed_root) == signature(base_node)
        root = "cut" + tag
        terms.append(decl_options + "theorem " + root + " : " + signature(base_node) + " := " + subname(key) + "\n#print axioms " + root + "\n")
        source = "".join(imports) + math_header + "".join(terms) + closed
        assert compile_module(cut, [ns + root], 600, source.encode())
        stats["repaired"].append({"name": cut, "leaves": len(leaves), "joins": len(joins)})
    frontier = "Frontier" + group
    imports = "".join("import Cut" + str(t) + "\n" for t in indices)
    assert compile_module(frontier, [], 300, imports.encode())
    print("RANK12_RECOVERY", json.dumps(stats), flush=True)
elif mode=="join":
    restore("base-artifact");restore("prefix-artifacts")
    assert compile_module("AllRank12",[ns+"all_words"],600)
else:raise RuntimeError("unknown stage")
