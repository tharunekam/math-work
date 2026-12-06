"""Deterministic regressions for the immutable-version census continuation."""
import argparse
from copy import deepcopy
import importlib.util
from pathlib import Path
import json
import sys

def run(c):
    a,b,h,j,k=(v*40 for v in "abcde")
    when="2026-12-06T18:23:24Z"
    later="2026-12-06T20:30:00Z"
    original={"proof_path":c.PATH,"started_utc":when,
        "positive_control":{"oid":c.POS,"candidate":{"path":c.PATH,"oid":c.BLOB}},
        "negative_control":{"oid":c.NEG,"candidate":None}}
    def node(n,head=h,base=b,state="OPEN",stamp=when):
        return {"number":n,"headRefOid":head,"baseRefOid":base,"baseRefName":"main",
                "state":state,"updatedAt":stamp,"mergedAt":stamp if state=="MERGED" else None}
    def row(n,head=h,base=b,entry=None):
        return [n,"main",base,head,"OPEN",when,entry]
    rows=[row(i) for i in range(1,101)]
    rows[7]=row(8,head=a,entry=k)
    progress=[{"phase":"open","page":1,"rows":100,"next":{"hasNextPage":True,"endCursor":"archived"},
               "hit_count":1,"unresolved":0,"utc":when}]
    tested=[]
    def ok(title):
        tested.append(title)
    def rejects(fn):
        try: fn()
        except (ValueError,KeyError):
            return
        raise AssertionError("rejection expected")
    cache,last=c.validate_members(original,progress,rows+[row(101)])
    assert len(cache)==101 and cache[8,b,a]==k and last["next"]["endCursor"]=="archived"
    ok("native prefix, positive, and a partial next page")
    meta={"id":c.ARTIFACT,"workflow_run":{"id":c.RUN,"head_sha":c.SOURCE},"digest":"sha256:"+c.ARCHIVE}
    c.check_metadata(meta)
    rejects(lambda:c.check_metadata(dict(meta,id=c.ARTIFACT+1)));ok("wrong archive identity")
    rejects(lambda:c.check_metadata(dict(meta,workflow_run={"id":c.RUN,"head_sha":a})));ok("wrong producing source")
    rejects(lambda:c.check_metadata(dict(meta,digest="sha256:"+a)));ok("wrong published archive digest")
    c.check_archive(b"abc",3,"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    rejects(lambda:c.check_archive(b"abd",3,"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));ok("altered downloaded ZIP bytes")
    bad=deepcopy(original);bad["negative_control"]={"oid":c.NEG}
    rejects(lambda:c.check_controls(bad)); ok("missing candidate differs from explicit absence")
    bad=deepcopy(original);bad["positive_control"]["candidate"]["oid"]=a
    rejects(lambda:c.check_controls(bad));ok("wrong immutable positive control")
    bad=deepcopy(original);bad["proof_path"]="proofs/sibling.lean"
    rejects(lambda:c.check_controls(bad));ok("wrong registered path")
    bad=deepcopy(progress);bad[0]["hit_count"]=0
    rejects(lambda:c.validate_members(original,bad,rows));ok("wrong prior count rejected")
    bad=deepcopy(progress);bad[0]["next"]["endCursor"]=""
    rejects(lambda:c.validate_members(original,bad,rows));ok("absent prior cursor rejected")
    rejects(lambda:c.validate_members(original,progress,rows[:-1]));ok("truncated stored native rows")
    conflicting=rows+[row(8,head=a,entry=None)]
    rejects(lambda:c.validate_members(original,progress,conflicting));ok("immutable entry conflict")
    rejects(lambda:c.validate_members(original,progress,rows+[row(199,head=a,entry=None)]));ok("same commit cannot disagree across PRs")
    calls=[]
    def lookup(heads):
        calls.append(tuple(heads))
        return {hh:(a if hh==j else None) for hh in heads if hh!=k}
    checked,missing,queries=c.resolve([node(1),node(1,h,a),node(1,j),node(2,j),node(3,k),
                                       node(4,None),node(8,a),node(77,a,b)],cache,lookup)
    assert calls==[(j,k)] and queries==2 and missing==[[4,b,None],[3,b,k]]
    assert [x[-1] for x in checked]==[None,None,a,a,k,k]
    ok("same version, cached absent and present heads across new PR/base, new head, unresolved and genuine hit")
    assert checked[1][:4]==[1,"main",a,h] and checked[-1][:4]==[77,"main",b,a]
    ok("fresh PR/base tuple metadata is retained independently of immutable-head reuse")
    class Fake:
        def __init__(self, pages):
            self.pages=list(pages)
            self.calls=[]
        def page(self,state,order,direction,cursor):
            self.calls.append((state,order,direction,cursor))
            return self.pages.pop(0)
        def lookup(self,heads):
            return {z:None for z in heads}
    def page(nodes,nxt=None):
        return {"nodes":nodes,"pageInfo":{"hasNextPage":nxt is not None,"endCursor":nxt}}
    seed={"controls":original,"last_complete_page":last}
    st=c.first_state(seed)
    f=Fake([page([node(102,j)]),page([node(1),node(102,j),node(5,k)]),
            page([node(14,j,state="MERGED"),node(16,h,state="MERGED",stamp="2026-12-01T00:00:00Z")],"irrelevant"),
            page([node(1,"f"*40,stamp=later)]),page([node(1,k,stamp=later)])])
    history=[]
    while st["stage"]!="complete":
        rec=c.scan_page(st,seed,f,cache,later)
        c.add_rows(cache,rec["checked"]);history.append(rec);st=rec["next"]
    assert [x["from"]["stage"] for x in history]==list(c.STAGES)
    assert f.calls[0][-1]=="archived" and f.calls[1][-1] is None
    assert history[1]["lookup_distinct_heads"]==1 and history[2]["selected"]==1
    assert history[3]["lookup_distinct_heads"]==1 and history[4]["lookup_distinct_heads"]==0
    assert history[4]["from"]["since"]==later
    ok("original cursor suffix, reopened older PR, old merged cutoff, two fresh immutable open deltas")
    fake=Fake([page([node(1)],"archived")])
    rejects(lambda:c.scan_page(c.first_state(seed),seed,fake,cache,later))
    ok("stalled cursor fails closed")
    bad_page=Fake([page([node(1,state="MERGED")])])
    rejects(lambda:c.scan_page(c.first_state(seed),seed,bad_page,cache,later))
    ok("state mismatch cannot enter a fresh roster")
    return tested

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("source",type=Path)
    p=parser.parse_args().source
    spec=importlib.util.spec_from_file_location("w390_resume",p)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    print(json.dumps({"status":"passed","cases":run(m)}))
