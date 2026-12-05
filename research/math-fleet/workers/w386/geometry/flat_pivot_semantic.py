from pathlib import Path
import re,subprocess,time,resource,json,os,sys,hashlib
Q=Path(__file__).resolve().parent;N=Q.parent/'native';mode=sys.argv[1];goal=int(sys.argv[2]);j=Q/('flat-scalar-'+mode);f=j/('Sample'+str(goal)+'.lean');src=f.read_text();entry=int(re.search(r'hs \(W386Flat.db (\d+)\)',src)[1]);src=src.replace('import FlatPivot','import FlatPivotAdapter')
src=src[:src.index('#time theorem previous')]+f'''#time theorem admissible : (({entry}::hs).all (fun i => decide (i<{goal} ∧ W386Flat.db i<2^2304)))=true := by decide +kernel
theorem learned {{p : Nat → Prop}} (hop : ∀ i, p i → ¬p (W386Sweep.opp i))
    (earlier : ∀ j, j<{goal} → W386Sweep.Holds p (W386Flat.db j)) : W386Sweep.Holds p (W386Flat.db {goal}) :=
  W386Pivot.consequence hop W386Flat.db {goal} {entry} hs pv admissible numeric earlier
end W386FlatPivotSample
#print axioms W386FlatPivotSample.learned
''';name='Exact'+str(goal);(j/(name+'.lean')).write_text(src)
os.environ['LEAN_PATH']=':'.join(map(str,[j,N/(mode+'-flat8'),N/(mode+'-ground'),N,Q/('lex-'+mode),Q/'lex-geometry',Q]));t=time.monotonic();q=subprocess.run([str(Q.parents[2]/'checker-runtime/lean/bin/lean'),'-j1','-M','830','-o',name+'.olean',name+'.lean'],cwd=j,capture_output=True,timeout=100);d={'elapsed':round(time.monotonic()-t,3),'peak_kb':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'exit':q.returncode,'stdout':(q.stdout+q.stderr).decode(),'source_sha256':hashlib.sha256(src.encode()).hexdigest(),'source_bytes':len(src.encode())};print(d,flush=True);(j/(name+'.json')).write_text(json.dumps(d,indent=2)+'\n')

