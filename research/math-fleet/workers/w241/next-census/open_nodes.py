"""Enumerate every OPEN PR via direct cursor connections and reconcile closing/reopening races."""
import gzip,json,os,time,subprocess
from datetime import timedelta
from delta_inventory import OWNERS,STATE,fmt,now,parse,save
from direct_state import FIELDS,gql,record,updated,exact,population

def page(s,owner):
    scope=s["open_scans"].setdefault(owner,{"cursor":None,"ids":{},"pages":0,"observations":[],"repeat_ids":[]})
    q='query($owner:String!,$cursor:String){repository(owner:$owner,name:"open-math-agents"){pullRequests(states:OPEN,first:100,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}){totalCount nodes{'+FIELDS+'}pageInfo{endCursor hasNextPage}}}}'
    rows=gql(q,owner=owner,cursor=scope["cursor"])["pullRequests"]
    scope["pages"]+=1;scope["observations"].append([fmt(now()),rows["totalCount"]])
    for row in rows["nodes"]:
        n=str(row["number"])
        if n in scope["ids"] and scope["ids"][n]!=row["id"]:raise ValueError("cursor returned a reassigned PR identity")
        if n in scope["ids"]:scope["repeat_ids"].append(n)
        scope["ids"][n]=row["id"];record(s,owner,row)
    if not rows["pageInfo"]["hasNextPage"]:
        scope["finished"]=fmt(now())
        # Every legacy-open candidate omitted by the direct enumeration gets its own
        # actual PR object before its state can be changed.
        old=s["records"][owner]
        s["direct_todo"][owner]=sorted((n for n,r in old.items() if r[0]=="OPEN" and n not in scope["ids"]),key=int)
        scope["missing_from_cursor_to_reread"]=len(s["direct_todo"][owner])
        return True
    cursor=rows["pageInfo"]["endCursor"]
    if not cursor or cursor==scope["cursor"]:raise ValueError("nonadvancing open-PR cursor")
    scope["cursor"]=cursor;return False

def direct_absent_or_current(s,owner):
    todo=s["direct_todo"][owner]
    if not todo:return True
    n=todo[0];repo=owner+"/open-math-agents"
    def api(route):
        result=subprocess.run(["gh","api",route],capture_output=True,timeout=60)
        body=json.loads(result.stdout or b"{}")
        if result.returncode==0:return 200,body
        if body.get("status")=="404" or "(HTTP 404)" in result.stderr.decode(errors="replace"):return 404,body
        raise RuntimeError(result.stderr.decode(errors="replace")[:360])
    code,obj=api("repos/"+repo+"/pulls/"+n)
    if code==404:
        other,issue=api("repos/"+repo+"/issues/"+n)
        if other!=404 or n in s["open_scans"][owner]["ids"]:raise ValueError("inconsistent PR visibility")
        prior=list(s["records"][owner][n])
        s.setdefault("no_longer_public",{}).setdefault(owner,{})[n]={"previous":prior,"pull":code,"issue":other,"read":fmt(now())}
        s["records"][owner][n][0]="NO_LONGER_PUBLIC"
    else:
        if str(obj["number"])!=n:raise ValueError("not the requested direct PR")
        entry={"number":obj["number"],"id":obj["node_id"],"state":"MERGED" if obj["merged_at"] else obj["state"].upper(),
             "title":obj["title"],"headRefOid":obj["head"]["sha"],"updatedAt":obj["updated_at"],"mergedAt":obj["merged_at"]}
        record(s,owner,entry)
    del todo[0]
    return not todo

def main():
    s=json.loads(gzip.decompress(STATE.read_bytes()))
    if "open_scans" not in s:
        if s["direct_stage"]!=7 or any(r["missing_oids"] for r in s["direct_population"].values()):raise ValueError("uncertified direct seed")
        s.update(open_stage=0,open_scans={},open_begin=fmt(now()),open_ops=0,open_seed=15943678425)
    until=time.monotonic()+525;last=s["open_ops"];why=None
    try:
        while s["open_stage"]<7 and time.monotonic()<until:
            k=s["open_stage"];owner=OWNERS[k%2]
            if k<2:done=page(s,owner)
            elif k<4:done=direct_absent_or_current(s,owner)
            elif k<6:done=updated(s,owner,10+k,fmt(parse(s["open_begin"])-timedelta(minutes=2)))
            else:population(s);done=True
            if done:s["open_stage"]+=1
            s["open_ops"]+=1
            if done or s["open_ops"]%20==0:
                save(s);print("OPEN CURSOR",s["open_stage"],s["open_ops"],{o:len(v["ids"]) for o,v in s["open_scans"].items()},flush=True)
            time.sleep(0.25)
    except (RuntimeError,subprocess.TimeoutExpired) as e:why=str(e)
    finally:
        s["open_error"]=why;s["open_last"]=fmt(now());save(s)
        with open(os.environ["GITHUB_OUTPUT"],"a") as out:
            print("complete="+str(s["open_stage"]==7).lower(),file=out)
            print("progress="+str(s["open_ops"]>last).lower(),file=out)
        print("FINAL OPEN",s["open_stage"],s["direct_full_coverage"],s["direct_population"],why,flush=True)
if __name__=="__main__":main()
