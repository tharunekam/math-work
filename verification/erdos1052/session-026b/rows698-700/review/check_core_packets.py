#!/usr/bin/env python3
"""Read-only independent packet bindings and complete mathematical-template review."""
from pathlib import Path
import argparse, ast, hashlib, json, re

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--row", type=int, choices=[698,700], required=True)
    args=ap.parse_args()
    row=args.row
    scope={698:(14437,429,782,25,26,288230376151711744),700:(22133,741,809,26,27,18014398509481984)}[row]
    w,index,actions,segments,cursors,cutoff=scope
    base=Path("e1052-worktree/verification/erdos1052/session-026b/row736")
    packet=Path(f"e1052-026b/row{row}")
    own=Path("e1052-026b/review-698-700")
    checks=[]
    def check(name, condition):
        checks.append({"name":name,"passed":bool(condition)})
        if not condition: raise AssertionError(name)
    def binding(raw):
        return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob":hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()}
    def constants(path):
        result={}
        for node in ast.parse(path.read_text()).body:
            if not (isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)):
                continue
            try: value=ast.literal_eval(node.value)
            except (ValueError,TypeError):
                call=node.value
                if isinstance(call,ast.Call) and isinstance(call.func,ast.Attribute) and isinstance(call.func.value,ast.Name) and call.func.value.id=="json" and call.func.attr=="loads":
                    value=json.loads(ast.literal_eval(call.args[0]))
                else: continue
            result[node.targets[0].id]=value
        return result
    old_word=constants(base/"generation/generate_modules.py")["PACKED"]
    word=constants(packet/"generation/generate_modules.py")["PACKED"]
    original=(packet/f"inputs/CellOrdinary{w}.lean").read_text()
    check("original exact certificate repeated twice",re.findall(r"0x[0-9a-f]+",original)==[word,word])
    for file in ["harness/verify.py","harness/setup_runtime.py","inputs/PureNumericDefault.lean",
                 "inputs/Composition.lean","inputs/Adapter.lean","harness/accepted-runtime-manifest.json",
                 "authentication/lean-module.cpp"]:
        check("preserved exact bytes "+file,(packet/file).read_bytes()==(base/file).read_bytes())
    check("independent literal contract exact",
          (packet/f"review/ExpectedTypes{row}.lean").read_bytes()==(own/f"ExpectedTypes{row}.lean").read_bytes())
    def expected(source, generator=False):
        source=source.replace(old_word,"__ORIGINAL_LITERAL__")
        for before,after in [("Row736",f"Row{row}"),("row736",f"row{row}"),("row 736",f"row {row}"),
                             ("packed736",f"packed{row}"),("Ordinary19853",f"Ordinary{w}"),
                             ("ordinary19853",f"ordinary{w}"),("position640",f"position{index}")]:
            source=source.replace(before,after)
        for before,after in [(736,row),(19853,w),(640,index),(933,actions),(140737488355328,cutoff),(30,segments)]:
            source=re.sub(r"(?<![0-9])"+str(before)+r"(?![0-9])",str(after),source)
        if generator:
            source=source.replace("chunk < 29",f"chunk < {segments-1}")
        else:
            source=source.replace("len(cursors) == 31",f"len(cursors) == {cursors}")
        return source.replace("__ORIGINAL_LITERAL__",word)
    check("emitter all bytes are only independently enumerated row substitutions",
          expected((base/"generation/generate_modules.py").read_text())==(packet/"generation/generate_modules.py").read_text())
    check("Lean generator all bytes are only independently enumerated row substitutions",
          expected((base/"generation/GenerateRow736.lean").read_text(),True)==(packet/f"generation/GenerateRow{row}.lean").read_text())
    builder=constants(packet/"harness/build_manifest.py")
    auth=constants(packet/"authentication/authenticate.py")
    gen=constants(packet/"harness/generate.py")
    check("fixed input pins builder/auth equal",builder["FIXED"]==auth["FIXED"])
    check("ordered modules builder/auth equal",builder["MODULES"]==auth["MODULES"])
    check("ordered axiom names builder/auth equal",builder["AXIOM_TARGETS"]==auth["TARGETS"])
    prefix=f"lemmas.E1052Session026b.Row{row}"
    modules=["PureNumericDefault","lemmas.H3ResidualF2f3.Composition","lemmas.H3SegmentedF2f3.Adapter",
             prefix+".Cursors"]+[prefix+f".Segment{i:02}" for i in range(segments)]+[prefix+".Final",f"ExpectedTypes{row}"]
    check("exact full module inventory independently reconstructed",builder["MODULES"]==modules)
    old_builder=constants(base/"harness/build_manifest.py")
    names=f"E1052Session026b.Row{row}"
    targets=old_builder["AXIOM_TARGETS"][:14]+[names+".initial",names+".cutoff_exact"]+[
        names+f".segment{i:02}" for i in range(segments)]+[
        names+"."+name for name in ["residual_closed","position","accepted","closed"]]+[
        f"ExpectedTypes{row}.{name}_exact" for name in ["position","accepted","closed"]]
    check("exact named axiom inventory independently reconstructed",
          builder["AXIOM_TARGETS"]==targets and len(targets)==segments+23)
    for src,dst,size,digest,blob in gen["PINNED"]:
        check("generation pinned input "+src,
              binding((packet/src).read_bytes())=={"bytes":size,"sha256":digest,"git_blob":blob})
    mapping={"PureNumericDefault.lean":"inputs/PureNumericDefault.lean",
             "lemmas/H3ResidualF2f3/Composition.lean":"inputs/Composition.lean",
             "lemmas/H3SegmentedF2f3/Adapter.lean":"inputs/Adapter.lean",
             f"ExpectedTypes{row}.lean":f"review/ExpectedTypes{row}.lean",
             f"original/CellOrdinary{w}.lean":f"inputs/CellOrdinary{w}.lean"}
    for path,value in builder["FIXED"].items():
        check("manifest fixed pin "+path,binding((packet/mapping[path]).read_bytes())==value)
    for key,path in [("BUILDER","harness/build_manifest.py"),("ORCHESTRATOR","harness/generate.py"),
                     ("WORKFLOW","harness/prepared-workflow.yml"),("SETUP","harness/setup_runtime.py"),
                     ("PUBLISHER","harness/publish_owned.py"),("GENERATOR_SHA256",f"generation/GenerateRow{row}.lean"),
                     ("EMITTER_SHA256","generation/generate_modules.py")]:
        check("auth exact control pin "+key,auth[key]==hashlib.sha256((packet/path).read_bytes()).hexdigest())
    check("claim commit consistent",auth["CLAIM"]==builder["CLAIM"]==gen["CLAIM"]=="2371f445a9a0c571596c75f0f8bcd59681b55cf8")
    check("accepted runtime consistent",auth["RUNTIME"]==gen["RUNTIME_SHA"]=="58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a")
    check("auth audit offset depends on actual modules",'receipts[1 + 2 * len(MODULES)]["stdout"]' in (packet/"authentication/authenticate.py").read_text())
    for file in ["harness/generate.py","harness/build_manifest.py","harness/publish_owned.py",
                 "authentication/authenticate.py","harness/prepared-workflow.yml",
                 f"generation/GenerateRow{row}.lean","generation/generate_modules.py"]:
        check("no stale original-row labels "+file,
              not re.search(r"\b736\b|row736|Row736|19853|\b933\b",(packet/file).read_text()))
    report={"status":"STATIC_CORE_REVIEW_PASSED","proof_accepted":False,"row":row,"checks":checks,
            "files":[{"path":str(x.relative_to(packet)),**binding(x.read_bytes())}
                     for x in sorted(packet.rglob("*"))
                     if x.is_file() and "__pycache__" not in x.parts and x.suffix in [".py",".lean",".yml"] and "preparation" not in x.parts]}
    out=own/f"core-review-{row}.json"
    out.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"passed":True,"checks":len(checks),"report":str(out),**binding(out.read_bytes())}))
if __name__=="__main__":
    main()
