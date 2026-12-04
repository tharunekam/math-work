#!/usr/bin/env python3
"""Reconstruct the complete pairing and add independent cyclic/Sturm audits."""
import ast,datetime,json,math,subprocess,sys,tempfile,time
from pathlib import Path
from replay_ratio2 import LANE,GP,ENV,sha
sys.path.insert(0,str(LANE/'root/jacobi-review'))
from jacobi_sign import jacobi,determinant

here=LANE/'general/ratio2/matching-pairing/fisher-local';verified=here.parent/'verified';base=here.parent.parent
out=LANE/'root/checkpoint14-replay';out.mkdir(parents=True,exist_ok=True)
def source_hashes():
 result={};seen=set()
 def visit(p):
  p=p.resolve()
  if p in seen:return
  seen.add(p);result[str(p.relative_to(LANE))]=sha(p)
  for line in p.read_text().splitlines():
   h,n=line.split(maxsplit=1);q=(p.parent/n).resolve()
   assert q.is_relative_to(LANE) and sha(q)==h,(p,n)
   result[str(q.relative_to(LANE))]=h
   if q.name.endswith(('SHA256SUMS','.sha256')):visit(q)
 visit(here/'FISHER_LOCAL_SHA256SUMS');visit(verified/'FISHER_GLOBAL_SHA256SUMS')
 for n in ['root/fisher_real_sturm.gp','root/jacobi-review/jacobi_sign.py']:
  result[n]=sha(LANE/n)
 return result
before=source_hashes();started=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
masks=[8404992,10649644,2277420]
inputs=[base/n for n in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']]
inputs += [verified/n for n in ['setup.gp','fisher.gp','fisher_product.gp']]
inputs += [here/n for n in ['charts.gp','places.gp','charts_verify.gp','dyadic_norms.gp','evaluate.gp']]
rows=['bf=pairnf;F=vector(3);']
for i,mask in enumerate(masks,1):
 rows += [f'read({json.dumps(str(verified/str("point"+str(mask)+".gp")))});',
  f'RM=matrix(2,2,j,k,nfbasistoalg(bf,Col(chartBasis[{i}][2*(j-1)+k])));',
  f'F[{i}]=changeFisher(fisherData(currentMask,pointMatrix),RM);']
rows += [f'evalFisher(F,{masks});',f'read({json.dumps(str(LANE/"root/fisher_real_sturm.gp"))});']
driver_text='\n'.join(rows)+'\n'
(out/'two-fisher-local-driver.gp').write_text(driver_text)
command=[str(GP),'-fq','-s','800M',*[str(p) for p in inputs],str(out/'two-fisher-local-driver.gp')]
run=subprocess.run(command,cwd=here,env=ENV,capture_output=True,timeout=600)
raw=out/'two-fisher-local.gp.stdout';err=out/'two-fisher-local.stderr';raw.write_bytes(run.stdout);err.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
lines=run.stdout.decode().splitlines()
def one(prefix):
 values=[ast.literal_eval(x[len(prefix):]) for x in lines if x.startswith(prefix)]
 assert len(values)==1,(prefix,len(values))
 return values[0]
cyclic=one('CYCLIC EVIDENCE ');stored=json.loads((here/'cyclic_good.json').read_text())
assert cyclic==[stored[k] for k in ['norm','residue','jacobi','numerator_basis_vector','ideal_basis_columns_as_matrix_rows']]
n,res,symbol,v,h=cyclic;assert len(h)==len(v)==15 and h[0][0]==n
assert all(h[i][j]==int(i==j) for i in range(1,15) for j in range(15))
assert determinant(h)==n and n>0 and n%2==1
assert (v[0]-sum(h[0][j]*v[j] for j in range(1,15)))%n==res
assert math.gcd(res,n)==1 and jacobi(res,n)==symbol==-1
N,b,good,bad,finite,reals,real,total=one('FISHER LOCAL ')
report=dict(masks=masks,good_ideal_norm=N,cyclic_residue=b,good_product=good,
 finite=bad,finite_product=finite,real=reals,real_product=real,pairing_sign=total)
encoded=(json.dumps(report,indent=2)+'\n').encode();assert encoded==(here/'pairing.json').read_bytes()
sturm,sturm_product=one('ROOT REAL STURM ');assert len(sturm)==3 and sturm_product==real==-1
assert [[r[0],r[6]] for r in sturm]==reals
assert one('ROOT DYADIC DIMENSION ')==[12,1,8192,13]
assert good*finite*real==total==1
assert source_hashes()==before
target=out/'two-fisher-local.stdout';target.write_bytes(encoded)
audit=out/'two-fisher-local-extra.json';audit.write_text(json.dumps(dict(cyclic_hnf_independent=True,
 integer_jacobi=symbol,real_sturm_intervals=sturm,real_product=sturm_product,
 dyadic_squareclass_dimension=14,dyadic_norm_hyperplane_dimension=13),indent=2)+'\n')
receipt=dict(mode='two-fisher-local',started_at=started,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 seconds=time.monotonic()-tick,command=command,returncode=0,stderr_empty=True,source_sha256=before,
 gp_sha256=sha(GP),raw_gp_stdout_sha256=sha(raw),stdout_sha256=sha(target),stderr_sha256=sha(err),
 extra_audit_sha256=sha(audit),byte_identical_to=str((here/'pairing.json').relative_to(LANE)),
 pairing_sign=1,pairing_in_Q_mod_Z='0',full_rank_upper_bound_changed=False,original_problem_solved=False,
 scope='Complete matching-summand pairing is zero. This gives no full rank upper bound and does not imply vanishing against unknown nonmatching Selmer classes.')
(out/'two-fisher-local.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(dict(verified=True,pairing_sign=1,seconds=receipt['seconds'],extra_cyclic_and_real_audits=True)))
