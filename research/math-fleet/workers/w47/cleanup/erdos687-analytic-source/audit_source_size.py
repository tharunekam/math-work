"""Recount reachable original lines using byte-pinned source and kernel object archives."""
import collections,hashlib,itertools,json,zipfile
from pathlib import Path
root=Path(__file__).resolve().parent
sources=root/'sources.zip';objects=root/'objects.zip'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(sources)=='0e9265de9bd3d4e91ae9e00b7a43b789e40bf489f590f064047bb701025b6633'
assert digest(objects)=='4451e8b2f7f08b74f2e269719993cbd297d2a6870fd5b1fde151f9f589432434'
def normalized(text):
    # Retain source line coordinates. Ignore all whitespace even within strings,
    # deliberately allowing a stronger size relaxation than valid Lean formatting.
    out=[]; line=[]; i=depth=0; string=escape=comment=False
    while i<len(text):
        a=text[i];pair=text[i:i+2];i+=1
        if a=='\n':
            out.append(''.join(line));line=[];comment=False
        elif comment: continue
        elif depth:
            if pair=='/-':depth+=1;i+=1
            elif pair=='-/':depth-=1;i+=1
        elif string:
            if not a.isspace():line.append(a)
            if escape:escape=False
            elif a=='\\':escape=True
            elif a=='"':string=False
        elif pair=='/-':depth+=1;i+=1
        elif pair=='--':comment=True;i+=1
        elif not a.isspace():
            line.append(a)
            if a=='"':string=True
    if line:out.append(''.join(line))
    assert not depth and not string
    return out
with zipfile.ZipFile(sources) as zs,zipfile.ZipFile(objects) as zo:
    output={}
    for key in ['gap','mass']:
        original=json.loads(zo.read('analysis/closure-'+key+'.json')); ranges=collections.defaultdict(set)
        for row in original['resolved_spans'].values():
            first,_,last,_=row['span'];ranges[row['module']].update(range(first-1,last))
        memberships=collections.defaultdict(set);raw=0;stripped=0
        for module,indices in ranges.items():
            path=module.replace('.','/')+'.lean';source=zs.read(path).decode('utf-8');lines=source.splitlines(keepends=True);norm=normalized(source)
            raw+=sum(len(lines[i].encode()) for i in indices)
            for i in indices:
                val=norm[i];stripped+=len(val.encode())
                if val:memberships[val].add(module)
        assert raw==original['raw_declaration_line_bytes'],(raw,original['raw_declaration_line_bytes'])
        sizes=collections.Counter()
        for line,owners in memberships.items():sizes[frozenset(owners)]+=len(line.encode())
        distinct=sum(sizes.values());order=sorted(((sizes[frozenset({m})],m) for m in ranges),reverse=True)
        candidates=[]
        for (_,a),(_,b) in itertools.combinations(order,2):
            remaining=distinct-sizes[frozenset({a})]-sizes[frozenset({b})]-sizes[frozenset({a,b})]
            candidates.append((remaining,a,b))
        pair,a,b=min(candidates);output[key]=dict(kernel_visited=original['visited'],raw_reachable_declaration_bytes=raw,nonwhitespace_noncomment_line_bytes=stripped,distinct_normalized_lines=len(memberships),distinct_normalized_line_bytes=distinct,unpaid_over_cap=distinct-524288,largest_exclusive_modules=[{'module':m,'exclusive_bytes':n} for n,m in order[:5]],minimum_if_one_module_free=distinct-order[0][0],minimum_if_two_modules_free=pair,best_two_modules=[a,b])
    data={'signed_original_run':47722743205,'stock_cap':524288,'archives_sha256':{'source':digest(sources),'object_extraction':digest(objects)},'method':'Use the dependency-transitive source spans recovered from stock proof objects. Erase comments and every whitespace character; charge each distinct remaining whole source line at most once, even for unrelated scopes. Removing a module for free discards only lines lacking any other retained occurrence. These relaxations do not promise a legal or compilable source; this measures unchanged-line reuse. The analysis makes no claim about new proofs, arbitrary sub-line refactoring, or removing transitively dead modules following a new theorem.','results':output}
    (root/'source-line-lower-bounds.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(output))
