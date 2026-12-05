"""Verify completed modules from the original width-three job interrupted by its time cap."""
from hashlib import sha1,sha256
from pathlib import Path
import json
import re
import subprocess
import zipfile


def oid(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def interrupted(entry, zipped, folder, api):
    run=entry["run"]
    assert run==47555861806 and entry["source"]=="08d5d53b938677c9e57bf8b1c76baa5a2745f113"
    assert entry["digest"]=="sha256:a0c245c6ab04d9474dd750d2dcd6d0bf0a02c19f9b0b780eeee73bc525aa29e5"
    sha=entry["source"]
    def git(*args):
        return subprocess.check_output(["git",*args])
    git("fetch","--depth=1","--no-write-fetch-head","--filter=blob:none","origin",sha)
    assert git("rev-parse",sha+"^{commit}").decode().strip()==sha
    log=api("actions/jobs/"+str(entry["job"])+"/logs").decode("utf-8-sig")
    assert "The operation was canceled." in log and "lean.tar.zst: OK" in log and entry["digest"][7:] in log
    summaries=re.findall(r"\b(\w+): (\d+)/(\d+) exports, exit (\d+), passed (True|False)",log)
    assert len(summaries)==len(set(s[0] for s in summaries))==14
    assert {v[0] for v in summaries}=={"Rule30Gap16"+n for n in ("Packed","Sound","Orbit","Spacetime")}|{"W51ThreeRows","W51ThreeWitness"}|{"W51ThreeBank"+str(k) for k in range(8)}
    path="research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate"
    tree={}
    for line in git("ls-tree","-r",sha,path+"/western-gap16",path+"/seven-history").decode().splitlines():
        header,p=line.split("\t")
        if p.endswith(".lean"):
            leaf=Path(p).name
            assert leaf not in tree
            tree[leaf]=(header.split()[2],p)
    driver=git("show",sha+":"+path+"/gate-language/spatial-check/check.py").decode()
    assert "cmd = ['lean', '-j1', '--json', '-o', name+'.olean', name+'.lean']" in driver
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in driver
    assert "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235" in driver
    modules={}
    with zipfile.ZipFile(zipped) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        assert "receipt.json" not in z.namelist()
        for name,reports,total,exit_,flag in summaries:
            assert flag=="True" and exit_=="0" and reports==total
            source=z.read(name+".source.lean")
            expected,p=tree[name+".lean"]
            assert oid(source)==expected and not re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b",source)
            namespace,=re.findall(r"^namespace ([\w.]+)$",source.decode(),re.M)
            marks=[namespace+"."+n for n in re.findall(r"^#print axioms (\w+)$",source.decode(),re.M)]
            assert len(marks)==int(total)==len(set(marks))
            prefix=source+b"\n"
            lines="".join("#print axioms _root_."+n+"\n" for n in marks)
            assert z.read("compiled/"+name+".lean")==prefix+lines.encode()
            assert z.read(name+".stderr")==b""
            out=z.read(name+".stdout")
            answers={}
            for raw in out.splitlines():
                msg=json.loads(raw)
                assert msg.get("severity") not in ("warning","error")
                pos=msg.get("pos",{})
                rank=pos.get("line",0)-prefix.count(b"\n")-1
                if msg.get("severity")!="information" or pos.get("column")!=0 or not 0<=rank<len(marks):
                    continue
                n=marks[rank]
                assert n not in answers
                ans=msg["data"]
                if ans==f"'{n}' does not depend on any axioms":
                    ax=[]
                else:
                    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",ans,re.S)
                    assert m and m[1]==n
                    ax=[a.strip() for a in m[2].split(",") if a.strip()]
                assert set(ax)<={"propext","Quot.sound","Classical.choice"}
                answers[n]=ax
            assert set(answers)==set(marks)
            obj=z.read("compiled/"+name+".olean")
            assert obj
            modules[name]={"passed":True,"declarations":len(marks),"exit":0,"path":p,"matched_git_source":expected,
                           "command":["lean","-j1","--json","-o",name+".olean",name+".lean"],"axioms":answers,
                           "olean_sha256":sha256(obj).hexdigest(),"stdout_sha256":sha256(out).hexdigest()}
    assert sum(m["declarations"] for m in modules.values())==78
    reviewed={"run":run,"job":entry["job"],"artifact":entry["artifact"],"digest":entry["digest"],"bytes":entry["bytes"],
        "source_commit":sha,"source_tree":git("rev-parse",sha+"^{tree}").decode().strip(),"passed":False,"complete":False,
        "root_proved":False,"conclusion":"cancelled","modules":modules,"compiler_git":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
        "release_sha256":"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"}
    (folder/"immutable-provenance.json").write_text(json.dumps(reviewed,indent=2)+"\n")
    (folder/"diagnostics.json").write_text(json.dumps({"interruption":"15-minute hosted job limit","complete_modules":14,"verified_exports":78},indent=2)+"\n")
    return reviewed
