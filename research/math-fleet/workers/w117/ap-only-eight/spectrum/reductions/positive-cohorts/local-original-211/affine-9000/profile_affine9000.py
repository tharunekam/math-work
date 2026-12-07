"""Reproduce two deterministic, stratified interior-state samples from authentic Green17 tapes."""
import argparse
import collections
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def checked_replace(body, old, new):
    if body.count(old) != 1:
        raise ValueError("wrong parent source: " + old[:40])
    return body.replace(old, new)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("sources", type=Path, help="directory with verify_source.c, propagation_census.cpp, original.cnf and roster.json")
    parser.add_argument("rows", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("cases", type=Path, nargs="+", help="ZIP from collect.py or broad_driver.py case directory")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    root = args.sources.resolve()
    assert sha((root/"original.cnf").read_bytes()) == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    rows = args.rows.read_bytes()
    assert sha(rows) == "bc951f4fac51a897df1506b2d2d30477d2cbe021be253c0ba99ccde640c43722"
    assert len(rows.splitlines()) == 9000
    verify = (root/"verify_source.c").read_text()
    census = (root/"propagation_census.cpp").read_text()
    verify_sha = sha(verify.encode())
    census_sha = sha(census.encode())
    census = checked_replace(census, "if (argc!=3)", "if (argc!=4)")
    census = checked_replace(census, "if (inputs.size()!=2191)", "if (inputs.size()!=std::stoull(argv[3]))")
    verify = checked_replace(verify, "static int max_depth;", r'''static int max_depth;
enum { SAMPLE_MAX=192, STRATA=5 };
typedef struct { int length, signs[N]; uint64_t offset; } Sample;
static Sample sample[STRATA][SAMPLE_MAX];
static uint64_t seen[STRATA], rng[STRATA]={19,29,37,47,53};
static int path[N], pathlen;
static void remember(int sign) {
    if (pathlen>=N) { fputs("invalid path length\n",stderr); exit(3); }
    path[pathlen++]=sign;
}
static void sample_state(int depth) {
    if (depth<4 || depth>16 || (depth-4)%3) return;
    int bucket=(depth-4)/3;
    uint64_t n=++seen[bucket], i=n-1;
    if (n>SAMPLE_MAX) {
        uint64_t x=rng[bucket]; x^=x<<13; x^=x>>7; x^=x<<17;
        rng[bucket]=x; i=x%n;
    }
    if (i>=SAMPLE_MAX) return;
    Sample *s=&sample[bucket][i];
    s->offset=visits; s->length=pathlen;
    memcpy(s->signs,path,(size_t)pathlen*sizeof(*path));
}
static void dump_samples(void) {
    FILE *out=fopen(getenv("SIGNED_SAMPLE"),"w");
    if (!out) { fputs("sample open\n",stderr); exit(3); }
    for (int b=0;b<STRATA;b++) {
        uint64_t bound=seen[b]<SAMPLE_MAX?seen[b]:SAMPLE_MAX;
        for (uint64_t i=0;i<bound;i++) {
            Sample *s=&sample[b][i];
            fprintf(out,"%d %llu %llu",4+3*b,(unsigned long long)seen[b],(unsigned long long)s->offset);
            for (int j=0;j<s->length;j++) fprintf(out," %d",s->signs[j]);
            fputs("\n",out);
        }
    }
    fclose(out);
}''')
    verify = checked_replace(verify,"    visits++;","    int parent_path=pathlen; sample_state(depth);\n    visits++;")
    verify = checked_replace(verify,"        replay(rr,bb,depth+1);","        int sibling_path=pathlen; remember(x+1);\n        replay(rr,bb,depth+1);\n        pathlen=sibling_path; remember(-x-1);")
    verify = checked_replace(verify,"    if(branches==0)","    pathlen=parent_path;\n    if(branches==0)")
    verify = checked_replace(verify,"    replay(r,b,0);","    for (int i=3;i<argc;i++) remember(atoi(argv[i]));\n    replay(r,b,0); dump_samples();")
    src = args.out.resolve()
    for compiler,source,name,ext,flags in [
            ("gcc",verify,"sample","c",["-std=c11"]),("g++",census,"census","cpp",["-std=c++17"])]:
        (src/f"{name}.{ext}").write_text(source)
        subprocess.run([compiler,"-O2",*flags,str(src/f"{name}.{ext}"),"-o",str(src/name)],check=True)
    report={"original_sha256":sha((root/"original.cnf").read_bytes()),"added_rows_sha256":sha(rows),
            "parent_verifier_sha256":verify_sha,"parent_census_sha256":census_sha,
            "roster_minified_sha256":sha((root/"roster.json").read_bytes()),"cases":[]}
    roster=json.loads((root/"roster.json").read_text())
    assert len(roster)==2191
    def census_run(name,guards):
        with (src/(name+".guards")).open("w") as out:
            for g in guards: print(*g,0,file=out)
        out=subprocess.run([str(src/"census"),str(root/"original.cnf"),str(src/(name+".guards")),str(len(guards))],
                           input=rows,capture_output=True,check=True)
        (src/(name+".changes")).write_bytes(out.stdout)
        return dict(guards=len(guards),census=out.stderr.decode().strip(),changes=out.stdout.decode().splitlines(),
                    guard_input_sha256=sha((src/(name+".guards")).read_bytes()))
    report["root_inputs"]=census_run("historical",roster)
    for path in args.cases:
        if path.is_dir():
            corpus={str(p.relative_to(path)):p for p in path.rglob("*") if p.is_file()}
            read=lambda p: corpus[p].read_bytes()
            keys=list(corpus)
        else:
            archive=zipfile.ZipFile(path)
            keys=archive.namelist()
            read=archive.read
        summaries=[n for n in keys if Path(n).name=="summary.json"]
        assert len(summaries)==1,(path,summaries,keys[:30])
        summary=json.loads(read(summaries[0]))
        assert summary["complete"] and summary["guard"]==roster[summary["id"]]
        child=max(summary["children"],key=lambda c:c["replay"]["nodes"])
        node=summary["id"]
        raw=None
        for n in keys:
            if not n.endswith((".u16.gz",".u16")): continue
            data=read(n)
            if n.endswith(".gz"):
                if sha(data)!=child["gzip_sha256"]: continue
                data=gzip.decompress(data)
            if sha(data)==child["raw_sha256"]:
                raw=data
                break
        assert raw and len(raw)==child["bytes"],(node,keys[:30])
        (src/"current.u16").write_bytes(raw)
        seed=child["seed"]
        txt=src/f"{node}.samples"
        env=dict(os.environ,SIGNED_SAMPLE=str(txt))
        got=json.loads(subprocess.check_output([str(src/"sample"),str(root/"original.cnf"),str(src/"current.u16"),*map(str,seed)],env=env))
        assert got==child["replay"]
        sampled=[list(map(int,l.split())) for l in txt.read_text().splitlines()]
        guards=[r[3:] for r in sampled]
        assert all(g[:len(seed)]==seed and len(set(map(abs,g)))==len(g) for g in guards)
        assert len({r[2] for r in sampled})==len(sampled)
        c=census_run(str(node),guards)
        strata={}
        for i,r in enumerate(sampled):
            part=strata.setdefault(str(r[0]),{"total_nodes":r[1],"sampled":0,"sample_indices":[]})
            assert part["total_nodes"]==r[1]
            part["sampled"]+=1
            part["sample_indices"].append(i)
        for part in strata.values():
            indices=set(part.pop("sample_indices"))
            part["new_conflicts"]=sum(int(x.split()[0]) in indices and x.split()[1]=="excluded" for x in c["changes"])
            part["newly_forced_literals"]=sum(int(x.split()[0]) in indices and x.split()[1]=="forces" for x in c["changes"])
        report["cases"].append(dict(canonical_id=node,original_guard=summary["guard"],signed_child=seed,
                selected_positive=child["pick"],raw_sha256=sha(raw),replayed=got,strata=strata,
                samples_sha256=sha(txt.read_bytes()),**c))
    (src/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="cases"}))
    for case in report["cases"]: print(case["canonical_id"],case["replayed"],case["census"])
if __name__=="__main__": main()
