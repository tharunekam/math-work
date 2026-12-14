#!/usr/bin/env python3
"""Independently reconstruct a source-overlay Git tree from a flat immutable listing.
Only git cat-file and git ls-tree reads are used. No Git objects or refs are written.
"""
from pathlib import Path
from hashlib import sha1,sha256
import argparse,json,subprocess,time

def req(x,m):
 if not x:raise ValueError(m)
def oid(kind,b):return sha1(kind.encode()+b" "+str(len(b)).encode()+b"\0"+b).hexdigest()
def bind(b):return {"bytes":len(b),"sha256":sha256(b).hexdigest(),"git_blob":oid("blob",b)}
def check(b,e):req(bind(b)=={k:e[k]for k in ("bytes","sha256","git_blob")},"exact file binding")
def git(repo,*args):
 p=subprocess.run(["git","-C",str(repo),*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=60)
 req(p.returncode==0,"read-only git failed: "+p.stderr.decode(errors="replace"))
 return p.stdout
class Tree:
 def __init__(self,original=None):self.entries={};self.original=original
def directory(root,parts):
 node=root
 for part in parts:
  child=node.entries.get(part)
  if child is None:child=Tree();node.entries[part]=child
  req(isinstance(child,Tree),"overlay traverses existing non-directory")
  node=child
 return node
def digest_tree(tree,verify):
 entries=[]
 for name,value in tree.entries.items():
  req(name and b"/"not in name and b"\0"not in name,"canonical Git tree name")
  if isinstance(value,Tree):mode=b"40000";h=digest_tree(value,verify)
  else:mode,h=value
  entries.append((name,mode,h))
 entries.sort(key=lambda t:t[0]+(b"/"if t[1]==b"40000"else b""))
 raw=b"".join(mode+b" "+name+b"\0"+bytes.fromhex(h)for name,mode,h in entries)
 actual=oid("tree",raw)
 if verify:req(tree.original is not None and actual==tree.original,"initial flat-tree reconstruction mismatch")
 return actual

def main():
 p=argparse.ArgumentParser(description=__doc__)
 for n in ("repository","request","payload","manifest","archive","output"):p.add_argument("--"+n,type=Path,required=True)
 a=p.parse_args();start=time.perf_counter();raw=a.request.read_bytes();r=json.loads(raw)
 req(sha256(raw).hexdigest()=="09393f2d625679b3e41e3e3ff95809e37ce3adf794a363387690995cd875d958","exact reviewed request")
 req(r["kind"]=="E128_D2_FULL_ARCHIVE_SOURCE_COMMIT"and r["scope"]=="full_d2_core"and r["seed_path"]==[],"request scope")
 req((r["leaves"],r["groups"],r["shards"],r["generated_sources"])==(1272,40,24,1371),"request coverage")
 req(r["Lean_acceptance"]is False and r["full_D2_donor_proved"]is False and r["registered_stock_verdict"]is None,"transport scope")
 manifest_raw=a.manifest.read_bytes();check(manifest_raw,r["manifest"]);check(manifest_raw,r["decoded_manifest"]);m=json.loads(manifest_raw)
 archive_raw=a.archive.read_bytes();check(archive_raw,r["archive"])
 base=r["base_commit"];req(base=="f1df7857205cbd7326bfcd2f5c56e11cb6ba00b4","exact source base")
 commit=git(a.repository,"cat-file","commit",base);req(oid("commit",commit)==base,"base commit object identity")
 first=commit.split(b"\n",1)[0];req(first==b"tree "+r["base_tree"].encode(),"base root tree identity")
 listing=git(a.repository,"ls-tree","-r","-t","-z","--full-tree",base)
 root=Tree(r["base_tree"]);flat={};directories=0
 for record in listing.split(b"\0"):
  if not record:continue
  header,path=record.split(b"\t",1);mode,kind,h=header.split(b" ")
  req(path not in flat,"duplicate flat Git path");flat[path]=(mode,h.decode())
  parts=path.split(b"/");parent=directory(root,parts[:-1]);name=parts[-1]
  if mode==b"040000":
   req(kind==b"tree","tree entry kind");child=parent.entries.get(name)
   if child is None:child=Tree();parent.entries[name]=child
   req(isinstance(child,Tree)and child.original is None,"duplicate declared tree")
   child.original=h.decode();directories+=1
  else:
   req(mode in (b"100644",b"100755",b"120000",b"160000")and kind in (b"blob",b"commit"),"base file kind/mode")
   req(name not in parent.entries,"duplicate base file");parent.entries[name]=(mode,h.decode())
 req(digest_tree(root,True)==r["base_tree"],"base flat listing did not reconstruct entire original tree")
 for item in (r["manifest"],r["archive"]):
  req(flat[item["path"].encode()]==(b"100644",item["git_blob"]),"source transport file absent from base")
 preserved=[];added=[]
 for e in m["files"]:
  path=e["path"];parts=path.encode().split(b"/");parent=directory(root,parts[:-1]);name=parts[-1]
  old=parent.entries.get(name)
  if old is not None:
   req(old==(b"100644",e["git_blob"]),"existing path would be changed by overlay")
   preserved.append({"path":path,"git_blob":e["git_blob"]})
  else:added.append(path)
  parent.entries[name]=(b"100644",e["git_blob"])
 derived_tree=digest_tree(root,False);req(derived_tree==r["derived_tree"]=="f92fd0bb21e6f80529a1d83eb52ae81f64b833d5","independent complete overlay tree differs")
 req(preserved==r["existing_sources_preserved"]and len(added)==1371,"overlay change inventory")
 req(sum(x["bytes"]for x in m["files"])==r["total_source_bytes"]==49367499,"source byte total")
 payload=a.payload.read_bytes();check(payload,r["commit_payload"])
 expected=("tree "+derived_tree+"\nparent "+base+
 "\nauthor Session 46fb verifier <swarm-verifier@users.noreply.github.com> 0 +0000"+
 "\ncommitter Session 46fb verifier <swarm-verifier@users.noreply.github.com> 0 +0000"+
 "\n\n[problem-Erdos128.erdos_128][sess-20261214-0605-46fb] checkpoint: exact full D2 source transport; no proof acceptance\n").encode()
 req(payload==expected,"exact deterministic commit payload")
 derived_commit=oid("commit",payload);req(derived_commit==r["derived_commit"]=="f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c","derived source commit identity")
 report={"session_id":"sess-20261214-0605-46fb","kind":"INDEPENDENT_FLAT_GIT_SOURCE_OVERLAY_REVIEW",
 "status":"exact_original_and_derived_tree_identity_pass","request":bind(raw),"manifest":bind(manifest_raw),"archive":bind(archive_raw),"commit_payload":bind(payload),
 "base_commit":base,"base_tree":r["base_tree"],"derived_tree":derived_tree,"derived_commit":derived_commit,
 "flat_entries_checked":len(flat),"base_directory_entries_checked":directories,"generated_paths_added":len(added),
 "existing_generated_paths_preserved":preserved,"all_unrelated_base_entries_preserved":True,
 "implementation_independent_of_materializer_overlay":True,"git_reads_only":["cat-file commit","ls-tree -r -t -z --full-tree"],
 "git_objects_written":False,"refs_or_index_changed":False,"Lean_execution_performed":False,"full_D2_donor_proved":False,
 "reviewer_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),"elapsed_seconds":time.perf_counter()-start}
 req(not a.output.exists(),"new report only");a.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
 print(json.dumps(report,sort_keys=True))
if __name__=="__main__":main()

