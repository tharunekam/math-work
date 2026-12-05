import gzip,json,pathlib,zipfile,collections
p=pathlib.Path(__file__).resolve().parent
read=lambda n:[json.loads(line) for line in gzip.open(p/n,'rt')];I=read('since-issues-official.jsonl.gz');P=read('updated-prs-official.jsonl.gz'); issues={x[0]:x for x in I if x[6]}; prs={}
for x in P:
 n=x[0]
 if n not in prs or x[2]>prs[n][2]:prs[n]=x
miss={n:x for n,x in issues.items() if n not in prs};gap={n:x for n,x in miss.items() if x[1]=='open' or x[5]};deltas={'issue_pr_missing_from_sorted_pr_metadata':list(miss.values()),'open_or_merged_missing_metadata':list(gap.values()),'disagree_state_between_passes':[n for n in prs.keys()&issues.keys() if tuple(prs[n][i] for i in [1,6])!=tuple(issues[n][i] for i in [1,5])]};c={}; m={}
with zipfile.ZipFile(p.parent/'native-small-sample/15917524506.zip') as z:
 for line in z.open('inventories.jsonl'):
  stream,n,oid=json.loads(line)
  if stream in ('lefttosolve2/open','lefttosolve2/open_delta'): c[int(n)]=oid
  if stream in ('lefttosolve2/merged','lefttosolve2/merged_delta'):m[int(n)]=oid
cut='2026-12-05T02:38:47Z'; audit=[]; counts=collections.Counter();
for n in sorted(set(issues)|{n for n,v in prs.items() if v[2]>=cut}):
 r=prs.get(n); h=issues.get(n);state=h[1] if r is None else r[1];merged=h[5] if r is None else r[6]
 if (h and r and h[3]>r[2]):state=h[1];merged=h[5]
 if state=='open':
  oid=r[3] if r else None; status='baseline_open_unchanged' if oid and c.get(n)==oid else 'current_open';
 elif merged:
  oid=r[7] if r else None; status='baseline_known_merge' if oid and m.get(n)==oid else 'recent_merge';
 else:counts['closed_unmerged']+=1;continue
 counts[status]+=1;audit.append({'pr':n,'status':status,'version':oid,'head':r[3] if r else None,'base':r[4] if r else None,'updated':r[2] if r else h[3]})

(p/'rest-union-observations.json').write_text(json.dumps(audit,separators=(',',':')));(p/'rest-metadata-gaps.json').write_text(json.dumps(deltas,indent=2));(p/'rest-needed-shas.txt').write_text('\n'.join(dict.fromkeys(a['version'] for a in audit if a['version'] and a['status'] in ('recent_merge','current_open')))+'\n');summary={'since':cut,'complete_since_issue_pr_ids':len(issues),'sorted_pr_ids':len(prs),'missing_ids':len(miss),'missing_open_or_merged':len(gap),'state_disagreement_prs':deltas['disagree_state_between_passes'],'counts':dict(counts),'unique_extra_sha':len(set((p/'rest-needed-shas.txt').read_text().splitlines()))};(p/'rest-reconciliation.json').write_text(json.dumps(summary,indent=2));print(summary);print('missing open/merged PR IDs',list(gap)[:150])
