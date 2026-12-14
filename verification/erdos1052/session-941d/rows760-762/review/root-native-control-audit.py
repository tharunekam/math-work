import urllib.request,hashlib,ast,difflib,json
cfg=json.loads("{\"source_commit\":\"f826e2150f4469490dc75a4694920b8ee1c42588\",\"old_base\":\"verification/erdos1052/session-941d/rows715\",\"new_base\":\"verification/erdos1052/session-941d/rows760-762\",\"new_claim\":\"15f773d1f87486078eec33cbef1b1bdee9593c0a\",\"tuple\":\"(760, 761, 762)\",\"rows\":[760,761,762],\"expected\":{\"pipeline.py\":\"bb4749fe86ddcccf5cd76cf988e4a9773dd6546e1775091516c01db93215f208\",\"publish.py\":\"ad3d4c13893fe173f7ca5d2f9cbc2b8442c7fd99abf43ae3ed8dbaa30ef3ec68\",\"verify.py\":\"d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044\",\"prepare_runtime.py\":\"b50fcea31e8a716f30dd52a4bee8b3772983f94a0a7eb875962a70b3706c9e51\"},\"original\":{\"pipeline.py\":\"3b255855f146d314804644b7db0d59e64a5a8de762e1c194fc1091572d59450c\",\"publish.py\":\"a2841b7802eee6af47bdb669ff0879e672757d407ae1da1f278661fa8d646578\",\"verify.py\":\"d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044\",\"prepare_runtime.py\":\"b50fcea31e8a716f30dd52a4bee8b3772983f94a0a7eb875962a70b3706c9e51\"}}")
base="https://raw.githubusercontent.com/tharunekam/math-work/"+cfg["source_commit"]+"/"+cfg["old_base"]+"/harness/"
report=[]
for name in cfg["expected"]:
 with urllib.request.urlopen(base+name,timeout=30) as r: raw=r.read(100001)
 assert hashlib.sha256(raw).hexdigest()==cfg["original"][name],name+" original hash"
 before=raw.decode();after=before
 if name in ("pipeline.py","publish.py"): after=after.replace(cfg["old_base"],cfg["new_base"]).replace("choices=(715,)","choices="+cfg["tuple"])
 if name=="pipeline.py": after=after.replace("97a5570f75684c55ec0033ec43190987707490bb",cfg["new_claim"])
 if name=="publish.py":
  desc=", ".join(map(str,cfg["rows"][:-1]))+", or "+str(cfg["rows"][-1])
  after=after.replace("E1052 row 715.","E1052 rows "+desc+".").replace('"row": 715','"row": '+str(cfg["rows"][0])).replace("row in (715,)","row in "+cfg["tuple"]).replace("row must be 715","row must be "+desc)
 ast.parse(after,filename=name)
 digest=hashlib.sha256(after.encode()).hexdigest();assert digest==cfg["expected"][name],name+" transformed hash"
 report.append({"file":name,"bytes":len(after.encode()),"sha256":digest,"ast_parse":"passed","unchanged":before==after,"diff":"".join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile="accepted/"+name,tofile="new-batch/"+name))})
print(json.dumps({"status":"PASS_NATIVE_SYNTAX_EXACT_NARROW_DIFF","session_id":"sess-20261214-0559-941d","source_control":cfg["source_commit"],"rows":cfg["rows"],"proof_execution":False,"checks":report},indent=2))