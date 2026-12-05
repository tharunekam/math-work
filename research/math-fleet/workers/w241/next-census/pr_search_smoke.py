import contextlib,datetime,importlib.util,io,json,gzip,pathlib,tempfile
path=pathlib.Path(__file__).resolve().parent/"pr_search.py"
spec=importlib.util.spec_from_file_location("walker",path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.time.sleep=lambda n:None
when=datetime.datetime(2026,12,5,15,0,tzinfo=datetime.timezone.utc)
def iso(i):return (when+datetime.timedelta(seconds=i)).strftime("%Y-%m-%dT%H:%M:%SZ")
metas=[{"number":i,"node_id":"n"+str(i),"created_at":iso(min(i,99) if i<101 else 100),"updated_at":iso(101)} for i in range(1,102)]
recent={"number":109,"node_id":"n109","created_at":iso(4),"updated_at":iso(120)}
def listing(owner,state,phase,cut,since,ceiling,page_num=1):
    if owner=="tharunekam":items=[]
    elif phase=="merged":items=[recent]
    elif phase=="updated":items=[metas[-1]]
    else:items=[v for v in metas if v["created_at"]>=since]
    return {"total_count":len(items),"incomplete_results":False,"items":items[:100]}
m.search=listing
pause=[True]
def nodes(owner,rows,deadline):
    for x in rows:
        n=x["number"]
        if n==36 and pause[0]:pause[0]=False;raise TimeoutError("simulated interruption after 35 immutable receipts")
        paths=["proofs/p"+str(n)+"-"+str(i)+".lean" for i in range(105 if n==5 else 1)]
        yield {"number":n,"state":"MERGED" if n==109 else "OPEN","headRefOid":str(n).zfill(40),"author":{"login":"test"},
               "updatedAt":x["updated_at"],"mergedAt":x["updated_at"] if n==109 else None,"changedFiles":len(paths),
               "files":{"nodes":[{"path":p} for p in paths[:24]],"pageInfo":{"hasNextPage":len(paths)>24,"endCursor":"next"}}}
def graph(query,vars,deadline):
    assert query==m.EXTRA and vars["n"]==5 and vars["after"]=="next"
    return {"pullRequest":{"headRefOid":str(5).zfill(40),"files":{"nodes":[{"path":"proofs/p5-"+str(i)+".lean"} for i in range(24,105)],"pageInfo":{"hasNextPage":False}}}}
m.actual_nodes=nodes;m.graph=graph
with tempfile.TemporaryDirectory() as tmp:
    m.ROOT=pathlib.Path(tmp);m.STATE=m.ROOT/"state.json.gz"
    with contextlib.redirect_stdout(io.StringIO()):m.main()
    d=json.loads(gzip.decompress(m.STATE.read_bytes()))
    assert not d["complete"] and len(d["records"]["lefttosolve2"])==35
    with contextlib.redirect_stdout(io.StringIO()):m.main()
    d=json.loads(gzip.decompress(m.STATE.read_bytes()))
    assert d["complete"] and len(d["stages"])==6 and len(d["records"]["lefttosolve2"])==102
    assert d["stages"]["lefttosolve2-all-open"]["rows"]==101
    assert d["stages"]["lefttosolve2-all-open"]["paths"]==205
    assert len(d["records"]["lefttosolve2"]["5"][-1])==105
print("passed: all six scopes, 101 exact open IDs, inclusive timestamp ties, 105-file pagination and a partial-page restart")
