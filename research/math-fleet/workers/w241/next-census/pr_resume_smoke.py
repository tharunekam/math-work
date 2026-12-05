import contextlib,datetime,importlib.util,io,json,gzip,os,pathlib,sys,tempfile
path=pathlib.Path(__file__).resolve().parent/"pr_resume.py"
spec=importlib.util.spec_from_file_location("walker",path); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
now=m.now(); now_s=now.isoformat(); earlier=(now-datetime.timedelta(days=3)).isoformat()
def row(n,files,kind="OPEN",updated=now_s):
    return {"id":str(n),"number":n,"state":kind,"headRefOid":str(n)*40,"createdAt":updated,"updatedAt":updated,
            "mergedAt":updated if kind=="MERGED" else None,"changedFiles":len(files),"author":{"login":"owner"},
            "files":{"nodes":[{"path":p} for p in files[:100]],"pageInfo":{"hasNextPage":len(files)>100,"endCursor":"more" if len(files)>100 else None}}}
paths=[f"proofs/finite-{i}.lean" for i in range(105)]
first=row(260,paths); second=row(270,["reductions/unit.R1.lean"])
merged=row(257,["proofs/other.lean"],"MERGED")
older=row(240,["proofs/old.lean"],"MERGED",earlier)
pause=[True]
def graph(query,vars,deadline):
    owner=vars["o"]
    if query==m.EXTRA:
        return {"pullRequest":{"headRefOid":first["headRefOid"],"files":{"nodes":[{"path":p} for p in paths[100:]],"pageInfo":{"hasNextPage":False}}}}
    assert query==m.PAGES
    next_=None
    if owner=="tharunekam":
        data=[]
    elif vars["order"]=="CREATED_AT":
        if vars["after"] is None:
            data=[first];next_="CURSOR_FIRST"
        else:
            if pause[0]:pause[0]=False;raise TimeoutError("simulated bounded runner")
            assert vars["after"]=="CURSOR_FIRST";data=[second]
    elif vars["s"]=="MERGED":data=[merged,older]
    else:data=[second,first]
    return {"pullRequests":{"totalCount":2,"nodes":data,"pageInfo":{"hasNextPage":next_ is not None,"endCursor":next_}}}
m.graph=graph
m.current_count=lambda owner,state,phase,cut: None
with tempfile.TemporaryDirectory() as folder:
    m.ROOT=pathlib.Path(folder); m.STATE=m.ROOT/"state.json.gz"
    with contextlib.redirect_stdout(io.StringIO()):m.main()
    previous=json.loads(gzip.decompress(m.STATE.read_bytes())); assert not previous["complete"] and previous["after"]=="CURSOR_FIRST"
    assert previous["records"]["lefttosolve2"]["260"][-1]==paths
    with contextlib.redirect_stdout(io.StringIO()):m.main()
    final=json.loads(gzip.decompress(m.STATE.read_bytes()))
    assert final["complete"] and len(final["stages"])==6 and set(final["records"]["lefttosolve2"])=={"257","260","270"}
    assert final["records"]["lefttosolve2"]["260"][-1]==paths and final["stages"]["lefttosolve2-merged"]["paths"]==1
    assert final["stages"]["lefttosolve2-all-open"]["pages"]==2
print("passed: 6 repository/state passes, interrupted cursor recovery, 105-path pagination, immutable head check, 48-hour merged cutoff")
