"""Reconstruct each original-case proof as genuine independently checked numerical and canonical Lean lemmas."""
from pathlib import Path
import json,hashlib,gzip,zipfile,subprocess,re,sys,shutil
D=Path(__file__).resolve().parent;sha=lambda b:hashlib.sha256(b).hexdigest()
FULL=Path('/workspace/scratch/3a5d334baf73/green17-chunks')
def emit(i):
 p=D/'six-direct';r=json.loads((p/(str(i)+'.json')).read_bytes());assert r['exit']==20
 raw=gzip.decompress((p/(str(i)+'.u16.gz')).read_bytes());assert sha(raw)==r['raw_sha256']
 dest=p/('case'+str(i));dest.mkdir(exist_ok=True)
 out=dest/'grammar';out.mkdir(exist_ok=True);stage=dest/'staged';stage.mkdir(exist_ok=True)
 pre='MathFleetF6Six'+str(i)
 s=(D/'original_generate.py').read_text().replace('GreenAP256','GreenHitting.'+pre).replace('seeds=(241,228,209,145,170,183,184,149)','seeds='+repr(tuple(v-1 for v in r['guard']))).replace('64a3ff0141a4d6f70b41de8fb1c509c39d24e00bcd7079e9730ad57a4800ad8b',sha(raw))
 s=s.replace('edges=[(a,d,tuple(a+j*d for j in range(17))) for d in range(1,16) for a in range(256-16*d)]','edges=[(a,d,tuple(a+j*d for j in range(17))) for d in range(1,18) for a in range(278-16*d)]+[(261,1,tuple(range(261,276)))]')
 z=r['independent'];s=s.replace('len(edges)==1920 and len(words)==201363',f"len(edges)==2279 and len(words)=={z['nodes']}")
 s=s.replace('a+256*(d-1)','(8191 if len(e)==15 else a+278*(d-1))').replace('rs=();bs=0\nfor x in seeds:','rs=(278,);bs=(1<<276)|(1<<277)\nfor x in seeds:')
 s=s.replace('dict(stats)=={"depth":21,"branch":45033,"forced":102933,"conflict":53397}',f"stats['conflict']=={z['true_conflicts']} and stats['branch']=={z['multiway_resolutions']} and stats['forced']=={z['single_red_inferences']}")
 s=s.replace('import APCore','import PureCut').replace('import APStates',f'import {pre}States').replace('basenames=[f"APShard',f'basenames=[f"{pre}Shard').replace('write("APStates.lean",states)',f'write("{pre}States.lean",states)').replace('write("APJoined.lean",join)',f'write("{pre}Joined.lean",join)').replace('p/"APJoined.lean"',f'p/"{pre}Joined.lean"')
 s=s.replace('(hp : HasEdges f) :\n    ¬ ∀ x ∈ seed','(hp : HasEdges f) (hi : initial.OK f) :\n    ¬ ∀ x ∈ seed').replace('assume_ok hn (initial_ok f) seed h','assume_ok hn hi seed h').replace('templateEight','sixRed').replace('"red":[],"blue":0','"red":[278],"blue":(1<<276)|(1<<277)').replace('sorted(p.glob("AP*.lean"))',f'sorted(p.glob("{pre}*.lean"))').replace('"positive_AP17_edges":len(edges)','"source_positive_edges":len(edges)')
 (dest/'generate.py').write_text(s);(dest/'source.u16').write_bytes(raw)
 subprocess.run([sys.executable,str(dest/'generate.py'),str(dest/'source.u16'),str(out),'--limit','240','--shards','24'],check=True,stdout=subprocess.DEVNULL)
 generated=json.loads((out/'partition.json').read_bytes());assert generated['true_AP_words']==z['nodes'] and generated['source_positive_edges']==2279
 split=(D/'original_split_numeric.py').read_text();logic=split[split.index('def declarations(src):'):split.index('def compile_modules(names):')].replace('GreenAP256','GreenHitting.'+pre);ns={'re':re};exec(logic,ns)
 core=(FULL/'original/PureCut.lean').read_bytes();assert sha(core)=='34bb8e47d97a0e0e73f2e085721b21a449beea0d61a0602d97e89489b6627c9c';(stage/'PureCut.lean').write_bytes(core)
 bridge=FULL/'terminal/linked-eight/original/terminal/OriginalBridge.lean';(stage/'OriginalBridge.lean').write_bytes(bridge.read_bytes())
 numeric=[pre+'States'];(stage/(numeric[0]+'.lean')).write_bytes((out/(numeric[0]+'.lean')).read_bytes())
 for j in range(24):
  n=pre+f'Shard{j:02}';m=(out/(n+'.lean')).read_text();blocks,fac=ns['parts'](n,m)
  for nm,source in blocks.items():(stage/(nm+'.lean')).write_text(source);numeric.append(nm)
  (stage/(n+'.lean')).write_text(fac);numeric.append(n)
 agg=pre+'Joined';numeric.append(agg);(stage/(agg+'.lean')).write_bytes((out/(agg+'.lean')).read_bytes())
 fin=pre+'Original';(stage/(fin+'.lean')).write_text(f'''import {agg}
import OriginalBridge
namespace GreenHitting.{pre}
theorem sixOriginal (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ seed, f x = true := by
  intro h
  have inside : ∀ x ∈ seed, x < 278 := by
    intro x hx
    simp [seed] at hx
    rcases hx with hx|hx|hx|hx|hx|hx <;> subst x <;> decide
  have he : ∀ x ∈ seed, extend f x = true := fun x hx => by
    simpa only [extend, if_pos (inside x hx)] using h x hx
  exact sixRed (noTriple_of_cnf hf) (edges_of_cnf hf) (initial_of_cnf hf) he
end GreenHitting.{pre}
#print axioms GreenHitting.{pre}.sixOriginal
''')
 mods=['PureCut',*numeric,'OriginalBridge',fin];facts=dict(case=i,guard=r['guard'],raw_sha256=sha(raw),ordered_nodes=z['nodes'],original_terminal_conflicts=z['true_conflicts'],cut_count=generated['chunk_count'],root=generated['root_cut'],modules=mods,source_sha256={n:sha((stage/(n+'.lean')).read_bytes()) for n in mods})
 (dest/'verified-inputs.json').write_text(json.dumps(facts,indent=2)+'\n')
 with zipfile.ZipFile(dest/'lean-sources.zip','w',zipfile.ZIP_DEFLATED,8) as ar:
  for n in mods:ar.writestr(n+'.lean',(stage/(n+'.lean')).read_bytes())
  for q in [dest/'verified-inputs.json',dest/'generate.py',out/'partition.json']:ar.writestr(q.name,q.read_bytes())
 print(i,len(mods),z['nodes'],generated['chunk_count'],(dest/'lean-sources.zip').stat().st_size,flush=True)
if __name__=='__main__':
 for i in sys.argv[1:]:emit(int(i))
