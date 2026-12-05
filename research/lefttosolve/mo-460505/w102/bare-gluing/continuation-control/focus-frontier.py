"""Find the next unreserved 64-case suffix range and retain stronger-screen follow-ups."""
import argparse
from datetime import datetime,timezone
import json
from pathlib import Path
PARENT='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7'
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--checkpoint-directory',type=Path,required=True);p.add_argument('--reservation-directory',type=Path,required=True);args=p.parse_args()
done=set(range(1,1178));occupied=set();deferred={135};surviving={};leased_fourth={};closed_fourth=[1177];closed_by_transfer=[]
for f in sorted(args.checkpoint_directory.glob('*.json')):
 r=json.loads(f.read_bytes());assert r['parent_sha256']==PARENT and r['third_orbit']==23
 a,b=r['first_case'],r['last_case'];ids=set(range(a,b+1));assert [v['case']for v in r['rows']]==list(range(a,b+1))
 if a==b==135:deferred.discard(135)
 else:
  assert 1178<=a<=b<=2820 and not done&ids
  done.update(ids)
 deferred.update(v['case']for v in r['rows'] if v['classification']=='DEFERRED_GEOMETRY')
 for v in r['rows']:
  if v['classification']=='SURVIVES_BOUNDED_SCREENS':surviving[v['case']]=v['host']
for f in sorted(args.reservation_directory.glob('*.json')):
 lease=json.loads(f.read_bytes())
 if lease.get('status')!='ACTIVE' or lease.get('sample')!=323 or lease.get('second_host_case')!=1392:continue
 if datetime.fromisoformat(lease['expires_utc'].replace('Z','+00:00'))<=datetime.now(timezone.utc):continue
 if lease.get('third_host_case'):
  leased_fourth[lease['third_host_case']]=[lease['orbit'],lease['first_case'],lease['last_case']];continue
 if lease.get('orbit')!=23:continue
 ids=set(range(lease['first_case'],lease['last_case']+1))
 assert not occupied&ids,'Overlapping committed active leases';occupied.update(ids)
for f in (args.checkpoint_directory.parent/'fourth-completions').glob('*.json'):
 row=json.loads(f.read_bytes())
 if row.get('fixed_third_host_excluded') is True and row['geometric_survivors']==0:
  case=row['third_host_case'];surviving.pop(case,None);deferred.discard(case)
  if row.get('fourth_orbit_ownership')=='RELEASED_BY_PARENT_OBSTRUCTION':closed_by_transfer.append(case)
  else:closed_fourth.append(case)
open_ids=[i for i in range(1178,2821) if i not in done and i not in occupied]
next_range=None
if open_ids:
 a=open_ids[0];b=a
 while b+1 in open_ids and b<a+63:b+=1
 next_range=[a,b]
print(json.dumps({'sample':323,'first_host_case':3,'second_host_case':1392,'third_orbit':23,'signed_total':2820,'third_cases_with_exhausted_excluding_fourth_orbit':sorted(set(closed_fourth)),'active_fourth_orbit_ranges':leased_fourth,'third_cases_closed_by_additional_parent_geometry':sorted(set(closed_by_transfer)),'third_hull_followups':sorted(deferred),'surviving_third_hosts_awaiting_further_work':surviving,'new_case_ids_remaining':len(open_ids),'next_unreserved_inclusive_range':next_range},sort_keys=True))
