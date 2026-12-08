"""Compare each open submission's complete file delta with a pinned canonical tree."""
from pathlib import Path
import argparse, json, subprocess
from datetime import datetime, timezone

def git(repo,*args):
    return subprocess.check_output(["git","--no-lazy-fetch","--git-dir="+str(repo),*args],text=True).strip()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("pr_repo",type=Path)
    p.add_argument("canonical_repo",type=Path)
    p.add_argument("manifest",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    manifest=json.loads(args.manifest.read_text())
    main=manifest["main"]
    def blob(repo,ref,path):
        line=git(repo,"ls-tree",ref,"--",path)
        return line.split()[2] if line else None
    rows=[]
    for item in manifest["pulls"]:
        n,head,base=item["pr"],item["head"],item["submission_base"]
        if git(args.pr_repo,"rev-parse","refs/pr/"+str(n))!=head:raise ValueError("Changed head: "+str(n))
        names=git(args.pr_repo,"diff-tree","-r","--no-renames","--name-only",base,head).splitlines()
        if len(names)!=item["reported_changed_files"]:raise ValueError("Incomplete PR delta: "+str(n))
        files=[]
        for path in names:
            tip=blob(args.pr_repo,head,path)
            upstream=blob(args.canonical_repo,main,path)
            files.append({"path":path,"submitted":tip,"on_canonical_main":upstream,"status":
                "same" if tip==upstream else "different" if upstream else "absent"})
        rows.append(dict(**item,files=files))
    result={"checked_utc":datetime.now(timezone.utc).isoformat(),"main":main,"pulls":rows,
        "open_pr_count":len(rows),"file_count":sum(len(r["files"]) for r in rows),
        "matching_files":sum(f["status"]=="same" for r in rows for f in r["files"]),
        "different_files":sum(f["status"]=="different" for r in rows for f in r["files"])}
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items() if k!="pulls"})
    for row in rows:
        for f in row["files"]:
            if f["status"]!="absent":print(row["pr"],f)
if __name__=="__main__":main()
