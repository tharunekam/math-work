"""Enumerate original supports under the five certified projected maxima."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,subprocess,time
from single_triple import norm,proj,bits,parity
root=Path(__file__).parent
@lru_cache(None)
def det(cols):
    if not cols:return 1
    return sum((-1)**i*v[0]*det(tuple(w[1:]for j,w in enumerate(cols)if i!=j))for i,v in enumerate(cols)if v[0])
def main():
    d=json.loads((root/'stage1.json').read_text());ts=list(map(tuple,d['original_types']));us=list(map(tuple,d['projected_types']));ui={v:i for i,v in enumerate(us)}
    starts=[];fixed=sum(1<<ts.index(tuple(v))for v in d['fixed_pivots'])
    for m in d['maximal_survivors']:
        upper=sum(1<<i for i,v in enumerate(ts)if not any(proj(v))or(m>>ui[norm(proj(v))[0]]&1))
        assert not(fixed&~upper);starts.append((fixed,upper))
    units=[sum(1<<i for i in ids)for ids in combinations(range(len(ts)),4)if abs(det(tuple(ts[i]for i in ids)))==1]
    rels=d['original_relations'];inp=[f'{len(ts)} {len(units)} {len(rels)} {len(starts)}',' '.join(map(str,units))]
    for r in rels:inp.append(' '.join(map(str,[parity(r['relation']),len(r['face_masks']),*r['face_masks']])))
    inp +=[f'{b} {m}'for b,m in starts]
    (root/'old-parity.txt').write_text(' '.join(str(parity(v))for v in ts)+'\n')
    (root/'lift-input.txt').write_text('\n'.join(inp)+'\n')
    with TemporaryDirectory()as tmp:
        exe=str(Path(tmp)/'lift')
        subprocess.run(['g++','-O2','-std=c++17',str(root/'incremental_search.cpp'),'-o',exe],check=True)
        p=subprocess.run([exe],cwd=root,input='\n'.join(inp)+'\n',text=True,capture_output=True,check=True)
    masks=sorted(set(map(int,p.stdout.split())));log=p.stderr
    (root/'lift-search.log').write_text(log)
    out={'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'cpp_sha256':hashlib.sha256((root/'incremental_search.cpp').read_bytes()).hexdigest(),'stage1_sha256':hashlib.sha256((root/'stage1.json').read_bytes()).hexdigest(),'starts':starts,'unit_four_masks':units,'survivors':masks,'progress':log.splitlines(),'scope':'No-unit original support with full binary column rank and necessary full binary relation rank; integral saturation and physical realization not inferred.'}
    (root/'stage2.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'units':len(units),'original_survivors':len(masks),'progress':log.splitlines()}))
if __name__=='__main__':main()
