"""Accept only a pinned W102 request and commit independently replayed native-prefix exclusions or domains."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import zlib

BRANCH = "research/math-fleet/w102"
BASE = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/"
OUTPUT = BASE + "hosted-prefix/eight-20261207/records/"
RESERVED = (2226, 2228, 2087, 4149, 4151, 503, 504, 693)

def call(*cmd, data=None, env=None):
    return subprocess.check_output(cmd, input=data, env=env)

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()

def prefix_key(prefix):
    return "_".join(f"m{m}-{i}" for m, i in prefix)

def sync():
    subprocess.run(["git", "fetch", "-q", "--no-tags", "--filter=blob:none", "origin", "refs/heads/"+BRANCH], check=True)
    return call("git", "rev-parse", "FETCH_HEAD").decode().strip()

def read_at(head, name):
    return call("git", "show", head + ":" + name)

def known_nodes(head):
    raw=call("git","ls-tree","-r","--name-only",head,"--",OUTPUT).decode().splitlines()
    result={}
    for name in raw:
        require(name.startswith(OUTPUT) and name.endswith(".json"),"unexpected record path")
        env=json.loads(read_at(head,name))
        require(env["version"]==1 and env["fixed"]==[7,1352],"wrong stored native scope")
        blob=zlib.decompress(base64.b64decode(env["proof_zlib_base64"],validate=True))
        require(sha(blob)==env["proof_sha256"],"invalid stored proof hash")
        pr=json.loads(blob); key=prefix_key(pr["prefix"])
        require(name==OUTPUT+key+".json" and key not in result,"wrong record prefix")
        require(pr["prefix"][0][1] in RESERVED and pr["prefix"][0][0]==19,"outside reserved roots")
        result[key]=pr
    return result

def frontier(parents,nodes):
    todo=[];seen=set()
    def visit(p):
        k=prefix_key(p)
        if k not in nodes:
            todo.append(p);return
        require(k not in seen,"invalid native branch cycle");seen.add(k)
        x=nodes[k]
        if "contradiction" in x:return
        for i in x["remaining"]:visit(p+[[x["required"],i]])
    for m in RESERVED:
        row=parents[m]
        for id in row["remaining"]:visit([[19,m],[row["required"],id]])
    require(set(nodes)==seen,"unreachable or out-of-order record")
    return sorted(todo,key=lambda p:(len(p),len(parents[p[0][1]]["remaining"]),p))

def commit_new(name, content, message, tmp):
    obj=call("git","hash-object","-w","--stdin",data=content).decode().strip()
    for attempt in range(10):
        head=sync()
        prior=subprocess.run(["git","rev-parse","--verify","--quiet",head+":"+name],stdout=subprocess.PIPE)
        if prior.returncode==0:
            require(prior.stdout.decode().strip()==obj,"concurrent different proof at the same native prefix")
            return head
        index=tmp/"staging-index"
        index.unlink(missing_ok=True)
        env=os.environ|{"GIT_INDEX_FILE":str(index)}
        call("git","read-tree",head,env=env)
        call("git","update-index","--add","--cacheinfo","100644",obj,name,env=env)
        tree=call("git","write-tree",env=env).decode().strip()
        new=call("git","commit-tree",tree,"-p",head,"-m",message).decode().strip()
        trial=subprocess.run(["git","push","--quiet","origin",new+":refs/heads/"+BRANCH],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if trial.returncode==0:
            require(read_at(new,name)==content,"postcommit bytes")
            return new
        last=trial.stderr.decode(errors="replace")
        if not any(t in last.lower() for t in ("fetch first","non-fast-forward","failed to update ref","cannot lock ref","stale info")):
            raise RuntimeError(last)
        time.sleep(min(attempt+1,5))
    raise RuntimeError("worker branch changed during every fast-forward attempt")

def main():
    req=json.loads(Path(sys.argv[1]).read_bytes())
    require(req["reservation"]=="eight-native19-20261207" and tuple(req["roots"])==RESERVED,"reservation mismatch")
    require(req["lean_free_finite_search"] is True and 1<=req["budget"]<=64,"bounded native-only request")
    for label in ("source_commit","parent_commit"):require(re.fullmatch("[0-9a-f]{40}",req[label]),label)
    require(re.fullmatch("[0-9a-f]{64}",req["parent_sha256"]),"parent digest")
    source=Path(BASE)
    require(call("git","rev-parse","HEAD").decode().strip()==req["source_commit"],"runner source mismatch")
    archive=read_at(req["parent_commit"],BASE+"class-propagation/next-eleven-boundaries.json")
    require(sha(archive)==req["parent_sha256"],"original boundary digest")
    parents={}
    for item in json.loads(archive)["records"]:
        if item["root"] not in RESERVED:continue
        raw=zlib.decompress(base64.b64decode(item["proof_zlib"],validate=True))
        require(sha(raw)==item["replay"]["sha256"],"incorrect initial coverage")
        row=json.loads(raw);require(row["root"]==[19,item["root"]],"incorrect initial marked row");parents[item["root"]]=row
    require(set(parents)==set(RESERVED),"missing complete parent partitions")
    head=sync();nodes=known_nodes(head);todo=frontier(parents,nodes)
    if len(nodes)!=req["expected_prior_records"] or sha(encode(todo))!=req["expected_frontier_sha256"]:
        print("A previous scientific checkpoint superseded this request.");return
    if not todo: return
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t);data=tmp/"data";data.mkdir()
        subprocess.run([sys.executable,str(source/"prepare-class-1352.py"),".",data],check=True)
        subprocess.run([sys.executable,str(source/"prepare-native-domain-projection.py"),".",data],check=True)
        exe=tmp/"project-native";subprocess.run(["g++","-std=c++17","-O2","-Wno-return-type",str(source/"project-signed-prefixes.cpp"),"-o",exe],check=True)
        for step in range(req["budget"]):
            todo=frontier(parents,nodes)
            if not todo:break
            p=todo[0];name=prefix_key(p);out=tmp/("proofs-"+str(step));out.mkdir()
            require(len(p)<35,"a full geometric native selection requires a separate original-model check")
            test=tmp/"one.tsv";test.write_text(" ".join(str(v) for pair in p for v in pair)+"\n")
            subprocess.run([exe,data,test,out],check=True,timeout=180)
            proof=(out/(name+".json")).read_bytes();pr=json.loads(proof)
            require(pr["prefix"]==p,"wrong resulting prefix")
            receipt=tmp/("replay-"+str(step)+".json")
            subprocess.run([sys.executable,str(source/"verify-signed-prefixes.py"),data,out,receipt],check=True,timeout=180)
            verified=json.loads(receipt.read_bytes())["records"];require(len(verified)==1 and verified[0]["sha256"]==sha(proof),"independent audit failed")
            env={"version":1,"fixed":[7,1352],"source_commit":req["source_commit"],"parent_commit":req["parent_commit"],"proof_sha256":sha(proof),
                 "proof_zlib_base64":base64.b64encode(zlib.compress(proof,9)).decode(),"coordinate_audit":verified[0]}
            action=("closed by "+pr["contradiction"]["terminal"]) if "contradiction" in pr else (str(len(pr["remaining"]))+" candidates at native"+str(pr["required"]))
            h=commit_new(OUTPUT+name+".json",encode(env),"mo-460505 W102: "+name+" "+action+" after independent coordinate replay",tmp);nodes[name]=pr
            print(h,name,action,flush=True)
        todo=frontier(parents,nodes)
        print(json.dumps({"records":len(nodes),"open_prefixes":len(todo),"next_request_frontier_sha256":sha(encode(todo)),"complete":not todo}),flush=True)

if __name__=="__main__":
    main()
