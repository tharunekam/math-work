"""Apply the four-column product collision solver to the transposed grid family."""
import argparse
import hashlib
import importlib.util
import json
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from fractions import Fraction
from pathlib import Path

from prime_power_search import factor
from transpose_search import Registry, add_child, certificate, original, task_plan, find_points, transpose, pair


def load_solver(path):
    spec=importlib.util.spec_from_file_location('square_product_solver',path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module



def stream_divisors(factors):
    """Balance two small divisor lists, then stream their Cartesian product."""
    groups = [[], []]
    sizes = [1, 1]
    for prime, exponent in sorted(factors.items(), key=lambda item: -item[1]):
        index = 0 if sizes[0] <= sizes[1] else 1
        groups[index].append((prime, exponent))
        sizes[index] *= exponent + 1

    def expand(group):
        values = [1]
        for prime, exponent in group:
            powers = [prime ** j for j in range(exponent + 1)]
            values = [v * power for v in values for power in powers]
        return values

    first, second = map(expand, groups)
    assert len(first) * len(second) == prod(e + 1 for e in factors.values())
    for a in first:
        for b in second:
            yield a * b


def main():
    base=Path(__file__).resolve().parent
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--solver',type=Path,required=True)
    cli.add_argument('--grids',type=Path,default=base/'transpose-final.json')
    cli.add_argument('--seeds',type=Path,default=base/'seeds.json')
    cli.add_argument('--original-products',type=Path)
    cli.add_argument('--engine',type=Path,required=True)
    cli.add_argument('--control',type=int,default=40)
    cli.add_argument('--output',type=Path,required=True)
    cli.add_argument('--stream-divisors',action='store_true',help='avoid allocating large divisor lists')
    opt=cli.parse_args()
    solver=load_solver(opt.solver)
    if opt.stream_divisors:
        solver.divisors = stream_divisors
    solver.controls()
    data=json.loads(opt.grids.read_text());seeds=json.loads(opt.seeds.read_text())
    r=Registry();original(r,seeds)
    for row in sorted(data['grids'],key=lambda x:x['id']):
        if not row['stage']:continue
        gid=r.add(tuple(row['compact_roots']),[Fraction(*a) for a in row['known_rows']],
                   dict(signed_grid=row['id']),row['stage'])
        assert gid==row['id']
    old=len(r.grids)
    cloud_links=[]
    def pool(known, columns, groups, next_stage, source):
        for hits,extra in sorted(groups.items()):
            if len(extra)<2:
                continue
            for selected in combinations(sorted(set(known)|extra),5):
                if sum(x in extra for x in selected)<2:
                    continue
                roots,rows,form=transpose(selected,[columns[j] for j in hits])
                target=r.add(roots,rows,dict(cloud_source=source,rows=[pair(y) for y in selected],
                                             hits=list(hits),**form),next_stage)
                cloud_links.append([source,list(hits),[pair(y) for y in selected],target])
    initial=[]
    previous_four=defaultdict(lambda: defaultdict(set))
    for stage in data['stages']:
        for idx,n,d,hits in stage['four_or_more']:
            previous_four[idx][tuple(hits)].add(Fraction(n,d))
    initial_four=defaultdict(lambda: defaultdict(set))
    signed_orig=json.loads((opt.grids.parent/'split-result.json').read_text())
    for i,n,d,hits in signed_orig['additional_four_or_more']:
        initial_four[i][tuple(hits)].add(Fraction(n,d))
    if opt.original_products:
        original_data=json.loads(opt.original_products.read_text())
        for i,n,d,hits in original_data['four_column_rows']:
            initial_four[i][tuple(hits)].add(Fraction(n,d))
            a,b,_=seeds[i-1]
            initial.append(add_child(r,[z*z-b[0]**2 for z in a],[z*z for z in b],Fraction(n,d),
                                     hits,1,dict(original_product_table=i)))
    for i,groups in sorted(initial_four.items()):
        a,b,_=seeds[i-1]
        pool({Fraction(z*z-b[0]**2) for z in a},[z*z for z in b],groups,1,dict(table=i))
    records=[];counts=Counter(); links=[]; additional_signed=[]
    seen_cycle=set()
    index=data['original_five_column_shapes']
    while index<len(r.grids) and not r.witnesses:
        g=r.grids[index];roots=g['roots'];cols=[z*z for z in roots]
        found,stats=solver.scan_table(cols,lambda i,j:factor(abs(roots[i]-roots[j]))+factor(roots[i]+roots[j]))
        counts.update(stats);known=list(sorted(g['known']))
        for t,hits in sorted(found.items()):
            if t in known:
                assert len(hits)==5
                counts['known_rows_recovered']+=1
                seen_cycle.add((index,t))
            elif len(hits)==5:
                witness=dict(grid=index,certificate=certificate([*known,t],cols))
                r.witnesses.append(witness)
                print('WITNESS',json.dumps(witness),flush=True)
            elif len(hits)==4:
                previous_four[index][tuple(hits)].add(t)
                child=add_child(r,known,cols,t,hits,g['stage']+1,dict(product_grid=index))
                links.append([index,t.numerator,t.denominator,list(hits),child])
            else:
                raise AssertionError((t,hits))
        records.append(dict(grid=index,known_recovered=sum((index,y) in seen_cycle for y in known),
                            factor_pairs=stats['factor_pairs'],divisors=stats['divisors']))
        if index>=old and not r.witnesses:
            tasks=task_plan([g])
            coords,signed_stats=find_points([g],tasks,opt.engine.resolve(),opt.control)
            scored=Counter();sign_links=[]
            for t in sorted(coords[index]):
                hits=[j for j,c in enumerate(cols) if solver.square_rational(t+c)]
                if t in known:
                    assert len(hits)==5
                    scored['known']+=1
                    continue
                scored['extra_'+str(len(hits))]+=1
                if len(hits)==5:
                    hit=dict(grid=index,certificate=certificate([*known,t],cols))
                    r.witnesses.append(hit)
                    print('WITNESS',json.dumps(hit),flush=True)
                elif len(hits)==4:
                    previous_four[index][tuple(hits)].add(t)
                    child=add_child(r,known,cols,t,hits,g['stage']+1,dict(signed_grid=index))
                    sign_links.append([index,t.numerator,t.denominator,hits,child])
            additional_signed.append(dict(grid=index,**signed_stats,counts=dict(sorted(scored.items())),
                                          generated_links=sign_links))
        pool(known,cols,previous_four[index],g['stage']+1,dict(grid=index))
        index+=1
    result=dict(signed_grids_sha256=hashlib.sha256(opt.grids.read_bytes()).hexdigest(),
                solver_sha256=hashlib.sha256(opt.solver.read_bytes()).hexdigest(),
                original_products_sha256=hashlib.sha256(opt.original_products.read_bytes()).hexdigest() if opt.original_products else None,
                starting_signed_shapes=old-data['original_five_column_shapes'],original_product_links=initial,
                counts=dict(sorted(counts.items())),table_records=records,generated_links=links,cloud_links=cloud_links,
                additional_signed_searches=additional_signed,
                direct_control_max_denominator=opt.control,
                additional_grids=[dict(id=g['id'],roots=g['roots'],known=[[y.numerator,y.denominator] for y in sorted(g['known'])],
                                       origins=g['origins']) for g in r.grids[old:]],
                witnesses=r.witnesses)
    opt.output.write_text(json.dumps(result,indent=2)+'\n')
    print(len(records),'scanned;',len(links),'four-cell extensions;',len(r.grids)-old,'new shapes;',
          len(r.witnesses),'witnesses;',result['counts'],flush=True)


if __name__=='__main__':
    main()
