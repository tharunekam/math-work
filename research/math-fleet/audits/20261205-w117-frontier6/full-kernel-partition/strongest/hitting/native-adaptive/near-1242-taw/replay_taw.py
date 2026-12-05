"""Recover real completed original-source binary subtrees even when the wider 1242 branch stays open."""
from pathlib import Path
import array,gzip,hashlib,json,os,subprocess,sys,tempfile,time
from simplify_units import simplify
here=Path(__file__).resolve().parent;hitting=here.parent.parent;part=int(sys.argv[1]);assert 0<=part<4
plan=json.loads((here/'partition.json').read_bytes());source=Path('research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha(source.read_bytes())==plan['source_sha256'];r=(hitting/'regional-first-four/canonical-roster.json').read_bytes();assert sha(r)==plan['canonical_roster_sha256'] and json.loads(r)[1242]==plan['canonical_guard']
rows=[list(map(int,s.split()[:-1]))for s in source.read_text().splitlines()[1:]]
for partProof in plan['original_rup']:
    known=set(partProof['assumptions']);hints=partProof['hints'];assert hints
    for k,h in enumerate(hints):
        c=rows[h-1];assert not any(x in known for x in c);free=[x for x in c if -x not in known]
        if k==len(hints)-1:assert not free
        else:assert len(free)==1;known.add(free[0])
assert git((here/'tawSolver.cpp').read_bytes())==plan['original_cpp_blob'] and git((here/'simplify_units.py').read_bytes())==plan['simplifier_blob'] and git((here/'known-tree.json').read_bytes())==plan['control_tree_blob']
out=Path('receipts').resolve();out.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory() as td:
    work=Path(td);cpp=(here/'tawSolver.cpp').read_text();tag='DLL_return_t dll(const Lit x) {'
    writer='''void trace_word(const Lit v) {
  static std::ofstream out("trace.bin",std::ios::binary);
  static unsigned long long count = 0;
  if (count == 2800000ULL) { out.flush(); std::exit(42); }
  const unsigned short w = static_cast<unsigned short>(static_cast<short>(v));
  const char bytes[2] = {static_cast<char>(w & 255), static_cast<char>(w >> 8)};
  out.write(bytes, 2); ++count;
}
'''
    assert cpp.count(tag)==cpp.count('if (push_unit_clause.contradiction()) goto only_neg_units;')==cpp.count('{const Lit y = branching_literal();')==cpp.count('const Lit x = branching_literal();')==1
    cpp=cpp.replace(tag,writer+tag).replace('if (push_unit_clause.contradiction()) goto only_neg_units;','if (push_unit_clause.contradiction()) {trace_word(0); goto only_neg_units;}').replace('{const Lit y = branching_literal();','{const Lit y = branching_literal(); trace_word(y);').replace('const Lit x = branching_literal();','const Lit x = branching_literal(); trace_word(x);')
    (work/'solver.cpp').write_text(cpp);subprocess.run(['g++','-std=c++11','-O3','-DNDEBUG','-mpopcnt',str(work/'solver.cpp'),'-o',str(work/'taw')],check=True)
    for ix in range(part,len(plan['children']),4):
        q=plan['children'][ix];opt=plan['alternatives'];assert q['guard']==plan['root']+[-x for x in opt[:ix]]+[opt[ix]]
        reduced=work/'reduced.cnf';m=simplify(source,reduced,q['guard']);raw=work/'trace.bin';raw.unlink(missing_ok=True)
        started=time.monotonic()
        try:
            p=subprocess.run([str(work/'taw'),str(reduced)],cwd=work,timeout=240,capture_output=True,text=True);status=p.returncode;log=p.stdout[-4500:]+p.stderr[-1200:]
        except subprocess.TimeoutExpired:
            status=124;log='External 240-second budget; replaying the flushed prefix.'
        assert status in [20,42,124],(status,log)
        tape=array.array('h');tape.frombytes(raw.read_bytes());assert tape.itemsize==2
        if sys.byteorder!='little':tape.byteswap()
        mapped=array.array('h',(0 if not x else (1 if x>0 else -1)*m['new_variable_to_old'][abs(x)-1] for x in tape))
        if sys.byteorder!='little':mapped.byteswap()
        data=mapped.tobytes();orig=work/'orig.u16';orig.write_bytes(data);gp=work/'scope.json';gp.write_text(json.dumps(q['guard']));res=work/'verified.json'
        subprocess.run(['node',str(here/'verify_binary.cjs'),str(source),str(here/'known-tree.json'),str(gp),str(orig),str(res),'full' if status==20 else 'partial'],check=True)
        v=json.loads(res.read_bytes());assert v['complete']==(status==20)
        for j,z in enumerate(v['fragments']):
            chunk=data[2*z['begin']:2*z['end']];compressed=gzip.compress(chunk,6,mtime=0);name=f"red{q['red']}-fragment{j}.i16.gz";(out/name).write_bytes(compressed);z.update(file=name,raw_sha256=sha(chunk),compressed_sha256=sha(compressed))
        v.update(head=os.environ['GITHUB_SHA'],original_sha256=sha(source.read_bytes()),guard=q['guard'],solver_sha256=sha(cpp.encode()),status=status,seconds=round(time.monotonic()-started,3),log=log,open_parent=not v['complete'],whole_H4_proved=False)
        (out/f"red{q['red']}.json").write_text(json.dumps(v,indent=2)+'\n');print('BINARY ORIGINAL',q['red'],v['complete'],len(v['fragments']),v['decisions'],v['leaves'],sum(z['end']-z['begin']for z in v['fragments']),flush=True)
