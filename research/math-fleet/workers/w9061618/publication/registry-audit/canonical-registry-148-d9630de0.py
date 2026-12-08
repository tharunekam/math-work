"""Compare exact blob identities in a checked registry, open fleet PRs and canonical main."""
import argparse,datetime,json,subprocess
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for name in ('repository','canonical','registry','pulls','output'): ap.add_argument(name)
arg=ap.parse_args()
def git(*a):return subprocess.check_output(['git','-C',arg.repository,*a])
tip=git('rev-parse',arg.canonical).decode().strip()
entries=json.loads(Path(arg.registry).read_bytes())['files']
pulls=json.loads(Path(arg.pulls).read_bytes())['pulls']
need={r['path'] for r in entries}|{r['prerequisite_path'] for r in entries if r.get('prerequisite_path')}|{f['path'] for q in pulls for f in q['files']}
found={}
for folder in {p.split('/',1)[0] for p in need}:
 for record in git('ls-tree','-z',tip+':'+folder).split(b'\0'):
  if not record:continue
  left,name=record.split(b'\t',1)
  path=folder+'/'+name.decode()
  if path in need:found[path]=left.split()[2].decode()
exact=[r for r in entries if found.get(r['path'])==r['blob']]
pull_rows=[{'pr':q['number'],'paths':[{'path':r['path'],'expected_blob':r['sha'],'current':found.get(r['path'])} for r in q['files']]} for q in pulls]
complete=[q['pr'] for q in pull_rows if q['paths'] and all(r['expected_blob']==r['current'] for r in q['paths'])]
out={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'canonical':tip,'registered':len(entries),'exact':exact,'present_prerequisites':{r['prerequisite_path']:found[r['prerequisite_path']] for r in entries if r.get('prerequisite_path') in found},'open_source_files':sum(len(q['paths']) for q in pull_rows),'all_sources_present':complete,'pull_comparisons':pull_rows}
Path(arg.output).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:out[k] for k in ('canonical','registered','exact','open_source_files','all_sources_present')}))
