"""Independently recheck projected subtrees using explicit chronological RUP witnesses."""
from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile,sys
where=Path(__file__).resolve().parent;root=where.parents[1]
source=(root/'checked_tree.cpp').read_text()
assert source.count('std::vector<Long> positive;')==1
source=source.replace('std::vector<Long> positive;','std::vector<Long> positive, negative_cut;')
needle='            if(!conflict&&q==queue.size())'
at=source.index(needle)
source=source[:at]+'''            if (!conflict) for(const auto &row:negative_cut) {
                bool satisfied=false;
                for(int k=0;k<5;++k) if (row.mask[k]&blue[k]) {satisfied=true;break;}
                if(satisfied)continue;
                int unit=0;
                for(int k=0;k<5;++k) {
                    auto free=row.mask[k]&~red[k];
                    if(!free)continue;
                    if(unit||(free&(free-1))) {unit=-1;break;}
                    unit=64*k+std::countr_zero(free)+1;
                }
                if(unit<0)continue;
                if(!unit){conflict=row.row;break;}
                queue.push_back({-unit,row.row});
            }
'''+source[at:]
source=source.replace('        for(int l:guard){if(!l', '''        std::ifstream extra(std::getenv("W117_EXTRA_CLAUSES"));
        if(!extra)fail("missing signed exclusion rows");
        while(extra>>first) {
            std::vector<int> row;
            for(int l=first;l;) {
                if(l>=0||-l>n||std::find(row.begin(),row.end(),l)!=row.end())fail("malformed exclusion");
                row.push_back(l);
                if(!(extra>>l))fail("incomplete exclusion");
            }
            if(row.size()<2)fail("unexpected short exclusion");
            Long pr;pr.row=db.size();
            for(int lit:row)pr.mask[w(-lit)]|=b(-lit);
            negative_cut.push_back(pr);db.push_back(row);
        }
        for(int l:guard){if(!l''')
sha=lambda raw:hashlib.sha256(raw).hexdigest()
formula=root/'input/inputs/formula.cnf'
assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
import os,time
with tempfile.TemporaryDirectory() as temp:
    t=Path(temp);cpp=t/'independent.cpp';cpp.write_text(source);exe=t/'independent'
    subprocess.run(['g++','-O3','-std=c++20','-o',str(exe),str(cpp)],check=True)
    verified={}
    for case in sys.argv[1:]:
        meta=json.loads((where/'incremental-children'/(case+'.json')).read_text())
        rec=meta['all'];extra=rec['extras']
        cut=t/'cuts';cut.write_text(''.join(' '.join(map(str,[-v for v in q]+[0]))+'\n' for q in extra))
        arc=(where/'incremental-children'/(case+'-all.ptree.gz') if rec['saved_original_terminals'] else root/'complete-checked'/(case+'.ptree.gz'))
        raw=gzip.decompress(arc.read_bytes());assert sha(raw)==rec['pruned_sha256']
        wire=t/'proof.u16le';wire.write_bytes(raw);start=time.monotonic()
        p=subprocess.run([str(exe),str(formula),str(wire),*map(str,rec['signed_guard'])],env={**os.environ,'W117_EXTRA_CLAUSES':str(cut)},check=True,capture_output=True,text=True)
        proof=json.loads(p.stdout)
        assert proof['verified'] and proof['operations']==rec['retained_operations']
        proof['unit_hints_including_cut_rows']=proof.pop('original_unit_hints')
        proof.update(elapsed=round(time.monotonic()-start,4),formula_sha256=sha(formula.read_bytes()),cut_file_sha256=sha(cut.read_bytes()),checker_sha256=sha(source.encode()),extra_exclusion_cubes=extra,guard=rec['signed_guard'],tree_sha256=sha(raw))
        verified[case]=proof
        out=where/'independent-pruned-cases';out.mkdir(exist_ok=True);(out/(case+'.json')).write_text(json.dumps(proof,indent=2)+'\n')
        print(case,proof['operations'],proof['unit_hints_including_cut_rows'],flush=True)

