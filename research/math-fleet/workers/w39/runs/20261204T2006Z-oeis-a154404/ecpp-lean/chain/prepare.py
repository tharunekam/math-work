#!/usr/bin/env python3
"""Check shared arithmetic, the registered conditional, and both already validated endpoints."""
import hashlib, os, sys
from pathlib import Path
from common import *

def main():
    packet,out,head=map(lambda s:Path(s).resolve(),sys.argv[1:4])
    key=core_id(packet); src=out/"sources"; src.mkdir(parents=True,exist_ok=True)
    info={"core_id":key,"run":os.environ["GITHUB_RUN_ID"],"head":os.environ["GITHUB_SHA"],"complete":False}
    write_json(out/"shared.json",info)
    done={}
    def module(name,body,names=(),deps=(),append=True):
        if append: body+="".join("\n#print axioms "+n+"\n" for n in names)
        path=module_path(src,name,".lean"); path.parent.mkdir(parents=True,exist_ok=True); path.write_text(body)
        binding=sha((key+"|"+"|".join(done[d]["olean_sha256"] for d in deps)).encode())
        done[name]=compile_module(name,path,out/"bin",list(names),binding,seconds=160)
    # The original registered counting definition is copied exactly. Its unresolved
    # universal declaration is deliberately omitted from this finite witness project.
    orig=(packet.parent/"lean"/"registered-statement.lean").read_bytes()
    if hashlib.sha1(b"blob "+str(len(orig)).encode()+b"\0"+orig).hexdigest()!="0272067ceb5dbe22f40398c65439db9d639994f3": raise ValueError("registered source differs")
    text=orig.decode(); fence="/-- The Hou–Zeng conjecture"
    if text.count(fence)!=1: raise ValueError("registered theorem boundary")
    module("OMAStatements.S_oeis_a154404",text.split(fence)[0]+"end OMA.S_oeis_a154404\n")
    module("RegisteredTarget",(packet/"chain"/"RegisteredTarget.lean").read_text(),["W39Registered.registered_positive_of_prime"],["OMAStatements.S_oeis_a154404"])
    module("ElementaryECPP",(packet/"ElementaryECPP.lean").read_text(),["W39ElementaryECPP.prime_order_bound","W39ElementaryECPP.prime_of_reduced_torsion"])
    module("ComputedTrace",(packet/"ComputedTrace.lean").read_text(),["Hex.ECPP.secant_rep","Hex.ECPP.tangent_rep","Hex.ECPP.computedBits_rep","Hex.ECPP.reduced_torsion_of_computedBits"])
    module("VerifiedSegment",(packet/"segment-benchmark"/"VerifiedSegment.lean").read_text(),["Hex.ECPP.replayBits_rep"],["ComputedTrace"])
    module("SegmentCore",(packet/"full-head"/"SegmentCore.lean").read_text(),["W39Segment.advance"],["VerifiedSegment"])
    old=(packet/"Terminal.lean").read_text(); sep="set_option maxRecDepth 100000 in"
    if old.count(sep)!=1: raise ValueError("terminal staging boundary")
    left,right=old.split(sep)
    module("LucasBase",left+"end W39ECPPTerminal\n",["W39ECPPTerminal.prime26399286116587"])
    module("Terminal208","import ElementaryECPP\nimport ComputedTrace\nimport LucasBase\nnamespace W39ECPPTerminal\n"+sep+right,["W39ECPPTerminal.row208_scalar","W39ECPPTerminal.row208_prime"],["ElementaryECPP","ComputedTrace","LucasBase"])
    manifest=read(head/"manifest.json")
    if manifest["inverse_checks"]!=9403 or len(manifest["segments"])!=197: raise ValueError("wrong head")
    for rel,item in manifest["files"].items():
        if digest(head/rel)!=item["sha256"]: raise ValueError("old head source hash mismatch "+rel)
    module("HeadStates",(head/"HeadStates.lean").read_text(),deps=["SegmentCore"])
    for i,name in enumerate(manifest["block_modules"],1):
        ns=["W39HardRow.ok%03d"%s["index"] for s in manifest["segments"] if s["module"]==i]
        module(name,(head/(name+".lean")).read_text(),ns,["HeadStates"],append=False)
    module("HeadProof",(head/"HeadProof.lean").read_text(),["W39HardRow.head_prime"],["ElementaryECPP",*manifest["block_modules"]],append=False)
    info["complete"]=True; info["terminal"]="26399286116587"; info["head_conditional"]=True
    write_json(out/"shared.json",info)
if __name__=="__main__":main()
