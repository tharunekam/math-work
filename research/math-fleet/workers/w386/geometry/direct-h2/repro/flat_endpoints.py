"""Generate geometry-sorted, explicit learned-clause endpoint proofs with ordinary Nat codecs."""
from pathlib import Path
import gzip,hashlib,json,re,sys,zlib
from hashlib import sha256
from render_endpoints import Q,N,OUT,KEYS,R,NS,scenario,reduction
import render_flat,compact_checks,compact_ground,source_descriptors,reason_codec,choose_hint_order,ordered_groups,assemble_flat
from certify import replay
from render import table
def trace(key):
 u,v,src,raw=scenario(key);db={i:c for i,(_,c) in enumerate(src,1)};m=len(db);ids=[];hs=[];inp=set();p=OUT/(key+'.lrat.gz')
 for l in gzip.open(p,'rt'):
  a=list(map(int,l.split()));z=a.index(0,1);i=a[0];c=tuple(a[1:z]);h=tuple(a[z+1:-1]);assert replay(c,h,db)==h;db[i]=c;ids.append(i);hs.append(h);inp.update(j for j in h if j<=m)
 order=sorted(inp,key=lambda i:source_descriptors.encode(src[i-1][0]));desc=[source_descriptors.encode(src[i-1][0]) for i in order];x=order+ids;inv={i:j for j,i in enumerate(x)}
 rows=[[2*(abs(l)-1)+int(l>0) for l in db[i]] for i in x];hh=[[inv[j] for j in h] for h in hs];return u,rows,len(inp),desc,hh
def main(key,w=1):
 u,rows,n,desc,h0=trace(key);job=OUT/'engine';job.mkdir(exist_ok=True);k=KEYS.index(key)+1
 sorted_h=[reason_codec.reorder(rows[n+i],r,rows,n+i) for i,r in enumerate(h0)]
 edges=choose_hint_order.graph(rows,n,sorted_h);from collections import Counter
 freq=Counter(i for h in sorted_h for i in h);h=sorted_h
 for it in range(2):
  v=choose_hint_order.reorder_all(sorted_h,edges,freq,choose_hint_order.transitions(h),'pairfreq')
  if len(zlib.compress(choose_hint_order.bytes_(v),4))<len(zlib.compress(choose_hint_order.bytes_(h),4)):h=v
 plans=[[x//w for x in r] for r in h];passed,peak=ordered_groups.replay(rows,n,plans,w)
 stream,first,pairs,depth=reason_codec.compress(plans);options=[]
 for low in [5,6,7]:
  t,stats=reason_codec.code_stream(stream,first,pairs,depth,low,7);options.append((len(t),t,stats))
 _,t,st=min(options,key=lambda o:o[0]);t='import Init\nnamespace W386Pools\n'+t+'end W386Pools\n';hfile=job/(key+'-groups'+str(w)+'.lean');hfile.write_text(t);(job/(key+'-ordered-groups.json')).write_text(json.dumps({str(w):{'sha256':sha256(t.encode()).hexdigest()}}))
 sd=source_descriptors.decoder()+source_descriptors.directory(desc,16)+'end W386Source\n';(job/(key+'-source-table.lean')).write_text(sd);(job/(key+'-source-audit.json')).write_text(json.dumps({'geometric_rows':n,'source_sha256':sha256(sd.encode()).hexdigest()})+'\n')
 ground=job/(key+'-ground');ground.mkdir(exist_ok=True);text=(N/'H3-c48-ground/GroundBase.lean').read_text();units='['+','.join('((%d,%d,%d),%s)'%(a,b,c,str(s).lower()) for a,b,c,s in u)+']';text=re.sub(r'def units : List W40Rules.Unit := \[[^\n]*','def units : List W40Rules.Unit := '+units,text);(ground/'GroundBase.lean').write_text(text)
 compact_ground.HERE=job;compact_ground.materialize(key);render_flat.HERE=job;render_flat.trace=lambda _: (rows,n,n,h);render_flat.generate(key,w);work=job/(key+'-flat'+str(w));(work/'FlatCompact.lean').write_text(compact_checks.compact(work));q=work/'FlatBase.lean';b=q.read_text();b=re.sub(r'def lits \(j : Nat\).*', 'def lits (j : Nat) := W386Source.sourceLiterals (W386Source.descriptor j)',b);q.write_text(b)
 full=(N/'FiniteRules.lean').read_text();sl=assemble_flat.sl;clean=assemble_flat.clean
 parts=[full[:full.index('namespace W93Rup')],'namespace W93Rup\n'+sl(full,'def Compatible','theorem compatible_seed')+'end W93Rup'];bits=(Q/'BitResolution.lean').read_text();parts.append(bits[:bits.index('theorem sat_top')]+'end W386Resolution')
 parts.extend([(N/'PhysicalAtoms.lean').read_text(),(N/'GeometrySound.lean').read_text(),sd,(ground/'GroundCompact.lean').read_text()]);pools=(N/'PoolRules.lean').read_text();parts.extend([pools[:pools.index('def pass :')]+'end W386Sweep',(N/'OrderedPool.lean').read_text(),(N/'H3-c48-ground/SweepBridge.lean').read_text()]);parts+= [(work/s).read_text() for s in ['FlatLearned.lean','FlatHints.lean','FlatBase.lean','FlatCompact.lean']]
 bridge=(N.parent/'RegisteredBridge.lean').read_text();parts.append(sl(bridge,'namespace W386Bridge','theorem forParent').replace('private theorem resultOfOutcome','theorem resultOfOutcome')+'end W386Bridge')
 parts.append('theorem OMA.solution : '+NS+'.H'+str(k)+''' := by
  intro g
  dsimp only
  intro hp no5 _ no6 ends flank extra
  apply W386Bridge.resultOfOutcome hp no5 no6
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,b⟩ := ends
  obtain ⟨c,d,e,f⟩ := flank
  obtain ⟨x,y⟩ := extra
  have units : W40Rules.UnitsHold g W386Ground.units := by
    intro u hu
    simp only [W386Ground.units,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let v : Nat → Prop := fun j => W386Physical.primitive g j = true
  apply W386Flat.unsat (W386SweepBridge.lit v) (W386SweepBridge.opposite v)
  intro j hj
  simpa only [W386Flat.db,if_pos hj,W386Flat.lits] using
    W386SweepBridge.holds (W386Ground.geometric (v := v) (g := g) (fun _ _ => Iff.rfl) hp hn units j hj)
''')
 text='import OMAReductions.R_'+R.replace('.','_')+'\nimport Mathlib\n\n'+'\n'.join(map(clean,parts));dest=OUT/('flat'+str(w))/'proofs'/(R+'.H'+str(k)+'.lean');dest.parent.mkdir(exist_ok=True,parents=True);dest.write_text(text)
 rec={'key':key,'width':w,'source':str(dest.relative_to(OUT)),'bytes':len(text.encode()),'sha256':sha256(text.encode()).hexdigest(),'base':n,'learned':len(h),'all_constraints_replayed':True,'checks':passed,'peak_visits':peak,'hint_bytes':len(t.encode()),'parts':[len(clean(x).encode()) for x in parts]};(OUT/(key+'-flat'+str(w)+'.json')).write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 1)

