"""Bind the mixed word intersections and test the univariate generic overlap graph."""
import json,sys,runpy,itertools
from collections import defaultdict
from pathlib import Path
P=Path(__file__).resolve().parent;pr=runpy.run_path(str(P/'projection.py'))

def common(A,rows):
    universal=[(i,z['form']) for i,r in enumerate(rows) for z in r['pieces'] if z['unrestricted']]
    required=11; sources=defaultdict(set);perRow=defaultdict(set)
    for i,r in enumerate(rows):
        for h in r['support']:
            sources[tuple(h)].add(i)
        if r['unrestricted']:perRow[i]
    graph=[set() for s in universal];exception=defaultdict(list)
    if len(perRow)>=required:
        for j,(ib,g) in enumerate(universal):
            for k,(ia,f) in enumerate(universal[:j]):
                if ia==ib:continue
                out=A.pair(min(f,g),max(f,g))
                if out is None:graph[k].add(j);graph[j].add(k)
                else:
                    for h in out:exception[h].append((k,j))
    def clique(g,candidates):
        best=[]
        def visit(picked,left):
            nonlocal best
            if len(picked)>len(best):best=picked
            if len(best)>=required:return
            for j,v in enumerate(left):
                if len(picked)+len(left)-j<=len(best) or len(best)>=required:return
                visit(picked+[v],[w for w in left[j+1:] if w in g[v]])
        visit([],list(candidates));return best
    generic=clique(graph,range(len(universal))) if len(perRow)>=required else []
    bound=len(generic) if len(perRow)>=required else len(perRow)
    if bound>=required:
        return {'genericOpen':True,'universalWordCount':len(perRow),'universalPieces':universal,
                'genericWitness':[(universal[j][0],universal[j][1]) for j in generic]}
    pool=[]
    for h in set(sources)|set(exception):
        rowsOn=sources.get(h,set());missing=required-len(rowsOn)
        if missing<=0:
            pool.append(h);continue
        if len(set(perRow)|rowsOn)<required:continue
        if len(perRow)<required:
            pool.append(h);continue
        g=[s.copy() for s in graph]
        for a,b in exception.get(h,[]):g[a].add(b);g[b].add(a)
        pick=clique(g,[i for i,(word,form) in enumerate(universal) if word not in rowsOn])
        if len(pick)>=missing:pool.append(h)
    return {'genericOpen':False,'universalWordCount':len(perRow),'universalPieces':len(universal),
            'genericAdjacentBound':bound,'isolatedWordPolynomials':len(sources),
            'mixedPolynomials':len(exception),'support':sorted(pool,key=lambda p:(len(p),p))}
if __name__=='__main__':
    m=int(sys.argv[1]);src=json.loads((P/f'words-{m}.json').read_text());rows=[]
    for f in sorted(P.glob(f'word-projections-{m}-*.json')):
        r=json.loads(f.read_text());assert r['start']==len(rows);rows.extend(r['rows'])
    assert len(rows)==len(src['words']) and [r['word'] for r in rows]==[r['word'] for r in src['words']]
    a=pr['Projection'](m,src);d={'model':m,**common(a,rows)}
    out=P/f'coordinates-{m}.json';t=out.with_suffix('.tmp');t.write_text(json.dumps(d,separators=(',',':'))+'\n');t.replace(out)
    print(m,d['universalWordCount'],d.get('genericAdjacentBound'),len(d.get('support',[])),d['genericOpen'])
