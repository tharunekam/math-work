"""Verify all source, OLean, dependency, and native audit hashes in the row corpus."""
import collections
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile

tree=sys.argv[1]
root="Row8984Unrestricted"
packages=[
 ("geometric foundation","fc4edf297d090362903275efe784f658a88189c5","beea722b75ccca9b9dc00d514dfe17f0bf0d1af771fce390ad2811ad405a0dd7"),
 ("interior chambers","e1c3d7f191ecaa57728cb96bd4124c93bd61f11a","ad911888f53658cde2cb6a288f17677765fe21afc1efb8fc80980a4fecdc89d0"),
 ("boundary chambers","ebc05e791da544d5477f9545fea51b508eb92159","f2f520414a264aa675976d39a6589c69f22138f29198ac93eedcaf5dae061162"),
 ("unrestricted theorem",sys.argv[2],sys.argv[3])]
def git(*args):
    return subprocess.check_output(["git","--git-dir=objects.git",*args])
def digest(b):
    return hashlib.sha256(b).hexdigest()
def git_blob(b):
    return hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()
def archive(b):
    assert b[:4]==bytes.fromhex("28b52ffd")
    buf=subprocess.check_output(["zstd","-dq","-c"],input=b)
    with tarfile.open(fileobj=io.BytesIO(buf)) as tar:
        m={}
        for f in tar:
            if f.isfile():
                name=f.name.removeprefix("./")
                assert name not in m and ".." not in name.split("/") and not name.startswith("/")
                m[name]=tar.extractfile(f).read()
        return m
wanted={}
for t in git("ls-tree","-r","-z",tree).decode().strip("\0").split("\0"):
    info,p=t.split("\t",1)
    assert re.fullmatch(r"FleetHelpers/\w+\.lean",p)
    wanted[p[13:-5]]=info.split()[2]
assert len(wanted)==214
accepted={}
deps={}
audit={}
case_expected={"FleetHelpers.Row8984.Cell%02d.good0"%i for i in range(66)}
face_expected={"FleetHelpers.Row8984.Face%d_%02d.ok0"%(z,j) for z in range(6) for j in range(11)}
active_package=""
def examine(raw,label):
    members=archive(raw)
    records=collections.defaultdict(list)
    def process_json(d):
        if not isinstance(d,dict):return
        if {"module","source","command","exit","olean_sha256"}<=d.keys():
            records[d["module"]].append(d)
        p=d.get("sources")
        if isinstance(p,dict):
            for v in p.values():
                if isinstance(v,dict):process_json(v)
        elif isinstance(p,list):
            for v in p:
                if isinstance(v,dict):process_json(v)
        a=d.get("audit")
        if isinstance(a,dict) and a.get("exit")==0:
            out=a.get("stdout","")
            for name in d.get("exports",[]):
                assert "'"+name+"'" in out
                line=next(l for l in out.splitlines() if "'"+name+"'" in l)
                allowed={v.strip() for v in line.partition("axioms: [")[-1].strip("]").split(",")}
                assert ("does not depend on any axioms" in line or allowed<={"propext","Classical.choice","Quot.sound"}),line
                audit[name]=line
    for path,b in members.items():
        if path.endswith(".json"):
            j=json.loads(b)
            process_json(j)
            if isinstance(j,dict):
                for k,v in j.items():
                    if k.endswith(".tar.zst") and k in members and isinstance(v,dict) and {"bytes","git","sha256"}<=v.keys():
                        sub=members[k]; assert len(sub)==v["bytes"] and git_blob(sub)==v["git"] and digest(sub)==v["sha256"]
    for path,b in members.items():
        if path.endswith(".tar.zst"):
            examine(b,label+"/"+path)
        if not path.startswith("sources/FleetHelpers/") or not path.endswith(".lean"):continue
        n=path.removeprefix("sources/FleetHelpers/").removesuffix(".lean")
        if n not in wanted or git_blob(b)!=wanted[n]:continue
        o=members["FleetHelpers/"+n+".olean"]
        assert b==git("cat-file","blob",wanted[n])
        os=digest(o)
        matching=[v for v in records[n] if v["source"]==wanted[n] and v["olean_sha256"]==os
                  and v["exit"]==0 and "-DwarningAsError=true" in v["command"]]
        assert matching,(label,n)
        if n in accepted:
            assert accepted[n][1]==os
        else:
            accepted[n]=(active_package,os)
        deps[n]=re.findall(r"^(?:public )?import FleetHelpers\.(\w+)",b.decode(),re.M)

for label,p,h in packages:
    active_package=label
    raw=git("cat-file","blob",p)
    assert git_blob(raw)==p and digest(raw)==h
    examine(raw,label)
seen=set()
def visit(n):
    if n in seen:return
    seen.add(n)
    for d in deps[n]:visit(d)
visit(root)
assert seen==set(accepted)==set(wanted)
final_decls=["FleetHelpers.Row8984."+x for x in ["stationary_upper","boundary_upper","weighted_upper","attained"]]
other_decls=["FleetHelpers.TemplateAtomBound.diffuse_of_counterexample","FleetHelpers.SimplexStationarity.conditional_eq"]
assert set(final_decls+other_decls)|case_expected|face_expected <= set(audit)
print(json.dumps({"source_tree":tree,"root":root,"lean":"4.33.1 819816b","mathlib":"0df444a360eaa60ab8c11dca51a86af692955474",
                  "all_transitive_sources_and_matched_exit_zero_oleans":len(seen),
                  "source_matches_by_package":dict(collections.Counter(x[0] for x in accepted.values())),
                  "reviewed_packages":[{"name":l,"git":p,"sha256":h,"format":"tar.zst"} for l,p,h in packages],
                  "separate_interior_chamber_audits":len(case_expected),"separate_boundary_chamber_audits":len(face_expected),
                  "direct_dependencies_and_end_theorem_axioms":[audit[x] for x in final_decls+other_decls]},indent=2))
