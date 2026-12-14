import urllib.request,hashlib,ast,difflib,json
cfg=json.loads("{\"source_commit\":\"f826e2150f4469490dc75a4694920b8ee1c42588\",\"old_base\":\"verification/erdos1052/session-941d/rows715\",\"new_base\":\"verification/erdos1052/session-941d/rows748-751\",\"new_claim\":\"6de6cce7e51d0ed95bfd06f4bf339c0707d9186b\",\"tuple\":\"(748, 750, 751)\",\"rows\":[748,750,751],\"expected\":{\"pipeline.py\":\"b9609a242bd4c60c293333e61d576b506295ee455fd2b8b0eb16bf55fb5188da\",\"publish.py\":\"5140a246333af0d359b2e5e1ec4b71a36f4a4b43854060b93c87d48acda504b2\",\"verify.py\":\"d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044\",\"prepare_runtime.py\":\"b50fcea31e8a716f30dd52a4bee8b3772983f94a0a7eb875962a70b3706c9e51\"},\"original\":{\"pipeline.py\":\"3b255855f146d314804644b7db0d59e64a5a8de762e1c194fc1091572d59450c\",\"publish.py\":\"a2841b7802eee6af47bdb669ff0879e672757d407ae1da1f278661fa8d646578\",\"verify.py\":\"d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044\",\"prepare_runtime.py\":\"b50fcea31e8a716f30dd52a4bee8b3772983f94a0a7eb875962a70b3706c9e51\"}}")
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