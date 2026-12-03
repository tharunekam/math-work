"""Saved-core resolution lifting. No SAT solver is started."""
import hashlib
import json
from pathlib import Path
import statistics
import sys
sys.dont_write_bytecode=True
import interface_model as interface
import signed_model as m

ROOT=Path(__file__).resolve().parent
SOURCE=Path('/tmp/w10-180210011b6a-packing/strategy/lazy-oracle')
OUT=Path('/tmp/w10-180210011b6a-packing/strategy/blocker-lifting')


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    source=(SOURCE/'parents.jsonl').read_text()
    if source and not source.endswith('\n'):source=source.rsplit('\n',1)[0]+'\n'
    (OUT/'parents-snapshot.jsonl').write_text(source)
    parents=[json.loads(line) for line in source.splitlines()]
    model=interface.build();base=model['clauses'];binary={}
    for i,c in enumerate(base,1):
        if len(c)==2:binary.setdefault(tuple(sorted(c)),i)
    shapes={i:m.baseline.cells(t) for i,t in enumerate(model['tiles'],1)}
    tile_ids={t:i for i,t in enumerate(model['tiles'],1)}
    holes_by_var={v:p for p,v in model['cross_holes'].items()}
    cache={};results=[];skipped=[]
    for parent in parents:
        if parent['kind']!='exact-quadrant-core':continue
        candidate=parent['candidate'];path=SOURCE/'candidates'/f'candidate-{candidate:06d}.json'
        if not path.exists():skipped.append(parent['parent_id']);continue
        if candidate not in cache:
            w=json.loads(path.read_text())['witness']
            chosen={tile_ids[tuple(t)] for t in w['tiles']}
            holes={model['cross_holes'][tuple(p)] for p in w['cross_holes']}
            flags={next(r['flag'] for r in model['flags'][q['quadrant']] if r['catalog_index']==q['catalog_index']) for q in w['quadrants']}
            cache[candidate]=(chosen,holes,flags)
        chosen,holes,flags=cache[candidate];true=chosen|holes|flags
        core=parent['core'];original=set(parent['clause'])
        assert original=={-x for x in core}
        assert all((x>0)==(abs(x) in true) for x in core)
        positives={x for x in core if x>0};negatives={-x for x in core if x<0}
        assert negatives<=set(shapes)
        if not negatives:continue
        hits={}
        for b in sorted(chosen|holes):
            hit={v for v in negatives if (shapes[b]&shapes[v])} if b in shapes else {v for v in negatives if holes_by_var[b] in shapes[v]}
            if hit:hits[b]=hit
        selected=positives&set(hits)
        covered=set().union(*(hits[b] for b in selected)) if selected else set()
        remaining=negatives-covered;extra=[]
        while remaining:
            b=max(hits,key=lambda x:(len(hits[x]&remaining),-x))
            assert hits[b]&remaining
            selected.add(b);extra.append(b);remaining-=hits[b]
        for b in reversed(extra):
            others=selected-{b};union=set().union(*(hits[x] for x in others)) if others else set()
            if negatives<=union:selected.remove(b)
        current=set(original);steps=[]
        for v in sorted(negatives):
            choices=[b for b in selected if v in hits[b]]
            b=min(choices,key=lambda x:(x not in positives,x))
            if b in shapes:
                point=min(shapes[b]&shapes[v]);ids=[binary[tuple(sorted([-v,-b]))]]
                assert set(base[ids[0]-1])=={-v,-b}
                kind='direct-tile-conflict'
            else:
                point=holes_by_var[b];cov=model['covered'][point]
                ids=[binary[tuple(sorted([-v,cov]))],binary[tuple(sorted([-cov,-b]))]]
                assert set(base[ids[0]-1])=={-v,cov} and set(base[ids[1]-1])=={-cov,-b}
                kind='tile-covered-hole-resolution'
            assert v in current and -v not in current and b not in current
            current.remove(v);current.add(-b)
            steps.append(dict(eliminated_positive_tile_literal=v,blocker=b,kind=kind,
                              conflict_cell=point,base_clause_ids=ids,derived_binary_clause=sorted([-v,-b])))
        lifted=sorted(current)
        assert set(lifted)=={-b for b in positives|selected}
        assert all(v<0 and -v in true for v in lifted)
        results.append(dict(parent_id=parent['parent_id'],candidate=candidate,quadrant=parent['quadrant'],
             original_core=core,original_clause=sorted(original),lifted_clause=lifted,
             original_size=len(original),lifted_size=len(lifted),resolution_steps=steps,
             exact_resolution_chain_checked=True,
             scope='Consequence of the independently checked C3333 quadrant core and unchanged interface base clauses. Exact3-hole quadrant context remains required.'))
    target=OUT/'lifted-cores.jsonl'
    with target.open('w') as f:
        for row in results:f.write(json.dumps(row,separators=(',',':'))+'\n')
    old=[r['original_size'] for r in results];new=[r['lifted_size'] for r in results]
    summary=dict(source_parent_log=str(SOURCE/'parents.jsonl'),snapshot=str(OUT/'parents-snapshot.jsonl'),
          snapshot_sha256=hashlib.sha256(source.encode()).hexdigest(),source_parent_count=len(parents),
          lifted_core_count=len(results),missing_candidate_records_skipped=skipped,
          original_sizes={'min':min(old),'median':statistics.median(old),'max':max(old)},
          lifted_sizes={'min':min(new),'median':statistics.median(new),'max':max(new)},
          strict_improvements=sum(b<a for a,b in zip(old,new)),equal_sizes=sum(b==a for a,b in zip(old,new)),
          larger_clauses=sum(b>a for a,b in zip(old,new)),output=str(target),
          output_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
          base_interface_cnf_sha256=json.loads((ROOT/'interface-model.json').read_text())['input_sha256'],
          source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          scope='Saved-core proof transformation only; no solver or new whole-board search.')
    (ROOT/'blocker-lifting-result.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))


if __name__=='__main__':main()
