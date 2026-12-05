"""Build the shortened geometry tape directly from genuine original-row conflict proofs."""
from collections import Counter
import gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parents[1];S=D.parent/'shared-units';sys.path.insert(0,str(S));import factor
sha=lambda b:hashlib.sha256(b).hexdigest()
cpp=(R/'checked_tree.cpp').read_text()
assert sha(cpp.encode())=='060f7a9261e09828764f53b7fb061bed1206f3c642a3b0ecb27e7388b4580d33'
needle='        ++leaves;hints+=ordered.size();'
assert cpp.count(needle)==1
build=cpp.replace(needle,'''        static std::ofstream traced(std::getenv("W117_TRACED_ROWS"));
        if(!traced)fail("missing source trace file");
        for (auto j:ordered) if (j<=21602) traced << j << ' ';
        traced << '\\n';
'''+needle)
with tempfile.TemporaryDirectory() as st:
    temp=Path(st);src=temp/'trace.cpp';src.write_text(build);exe=temp/'trace'
    subprocess.run(['g++','-std=c++20','-O3',str(src),'-o',str(exe)],check=True)
    for tag in sys.argv[1:]:
        parent=D/tag;anchor_file='origin.json' if (parent/'origin.json').is_file() else 'repair-summary.json'
        anchor=json.loads((parent/anchor_file).read_bytes());raw=gzip.decompress((parent/'verified.ptree.gz').read_bytes());guard=anchor['guard']
        assert sha(raw)==anchor['raw_sha256'] and anchor['verified_original']['verified']
        proof=temp/'tree';proof.write_bytes(raw);trace=temp/'hints'
        done=subprocess.run([str(exe),str(factor.frm),str(proof),*map(str,guard)],env=dict(os.environ,W117_TRACED_ROWS=str(trace)),capture_output=True,text=True,check=True)
        assert json.loads(done.stdout)==anchor['verified_original']
        ops=[v[0] for v in struct.iter_unpack('<H',raw)];i=len(ops);rowindex=iter(trace.read_text().splitlines());rowtotal=0
        def tree():
            global i,rowtotal
            i-=1;v=ops[i]
            if v:
                blue=tree();red=tree();return factor.T(v,(),red,blue,red.count+blue.count)
            ordinals=list(map(int,next(rowindex).split()));rowtotal+=len(ordinals)
            codes=tuple(factor.keys[j-1] for j in ordinals);return factor.T(codes=codes,count=Counter(codes))
        t=tree();assert i==0 and next(rowindex,None) is None
        new,stats=factor.process(t,guard,1);dest=parent/'compact';dest.mkdir(exist_ok=True)
        saved=dest/'tree.json';saved.write_text(json.dumps(new,separators=(',',':'))+'\n')
        selection=dict(native_proof=sha(raw),anchor_file=anchor_file,native_checker_source_sha256=sha(cpp.encode()),instrumented_tracer_sha256=sha(build.encode()),ordered_hint_lines_sha256=sha(trace.read_bytes()),guard=guard,original_formula_sha256=sha(factor.frm.read_bytes()),original_row_visits=rowtotal,best_threshold=1,best_row_visits=stats['row_visits'],tree_sha256=sha(saved.read_bytes()),counts=stats)
        (dest/'selection.json').write_text(json.dumps(selection,indent=2)+'\n')
        subprocess.run([sys.executable,str(S/'independent.py'),str(dest)],check=True)
        subprocess.run([sys.executable,str(S/'emit.py'),str(dest),'500'],check=True)
        f=dest/('F6Shared'+str(len(guard))+'.lean')
        subprocess.run([sys.executable,str(S/'read_lean.py'),str(f)],check=True)
        print(tag,selection['original_row_visits'],selection['best_row_visits'],flush=True)

