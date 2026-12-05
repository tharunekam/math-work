"""Replay the two restricted native pencil waves with the earlier C++ projector."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GEOMETRY_SHA = "027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323"
SOURCE_SHA = "66a51157eaffb3a0ebfa81fc6133a244d7ae02f29b4b6e8b5271ce902d51e299"
START = {
    1857: ("04e4d157454b681a33b3f459e0d7e6a76da3b72e008f75b0f9b9257a86fc7075","3c7f88b31be9584e871336e36e1127bdea042e7dfa35ea1968d0ba1fa31cff30"),
    1861: ("644c029b43900b3a9696866f2eb6fee0221c4fc3f1fc4deef1ec1bc083abef9f","12bf06ccbd2db814dd29575c1b8660ad047d79454fb694ecf09b554985cbf5d7"),
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def ternary_add(a,b):
    return sum(k*((a//k+b//k)%3) for k in (1,3,9,27,81,243,729))

def representative(x):
    return min(x,ternary_add(x,x))

def axes(first,second):
    focus={1,5,15,17,33,35,45,250,1322}
    for d,t in first+second:
        v=ternary_add(t,t)
        focus.add(min(d,representative(ternary_add(d,t)),representative(ternary_add(d,v))) if t else d)
    return sorted(focus)

def compile_projector(output,work):
    path=HERE.parent/'project-double-incidences.cpp'
    if digest(path)!=SOURCE_SHA:
        raise ValueError('unexpected canonical C++ projector')
    original=path.read_text()
    edits=[
      (' set<pair<int,int>> observed;', ' set<int> selected;{ifstream f(getenv("W102_SELECTED_AXES"));int a;while(f>>a)selected.insert(a);if(selected.empty())throw runtime_error("missing selected axes");}\n set<pair<int,int>> observed;'),
      (' if(!observed.emplace(a,t).second)continue;', ' if(!selected.count(a))continue;\n if(!observed.emplace(a,t).second)continue;'),
      (' save(argv[6],physical);',''' vector<uint32_t> minimum(V,V),next(V);
 for(int i=0;i<V;i++){int r=global.root(K[i]);minimum[r]=min(minimum[r],(uint32_t)i);}
 for(int i=0;i<V;i++)next[i]=minimum[global.root(K[i])];
 save(getenv("W102_NEXT_CLASSES"),next);
 save(argv[6],physical);''')]
    for anchor,replacement in edits:
        if original.count(anchor)!=1:
            raise ValueError('unexpected patch site')
        original=original.replace(anchor,replacement)
    source=work/'restricted.cpp'
    source.write_text(original)
    subprocess.run(['g++','-O2','-std=c++17',source,'-o',output],check=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['geometry45','prepared','case','flags_output','receipt_output']:p.add_argument(key,type=Path)
    args=p.parse_args()
    record=json.loads(args.case.read_bytes())
    model=record['case']['prior']
    groups=args.prepared/f'classes-{model}.bin'
    flag=args.prepared/f'flags-{model}.bin'
    if digest(args.geometry45)!=GEOMETRY_SHA or (digest(groups),digest(flag))!=START[model]:
        raise ValueError('unverified signed and physical antecedents')
    first=args.prepared/f'first-{model}.tsv'
    primary=[list(map(int,l.split())) for l in first.read_text().splitlines()]
    secondary=record['case']['table']
    focus=axes(primary,secondary)
    info=record['physical_prerequisite']
    if info['kind']!='two-restricted-native-waves' or info['only']!=focus:
        raise ValueError('different pencil set')
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        executable=work/'replay'
        compile_projector(executable,work)
        picked=work/'axes'
        picked.write_text(' '.join(map(str,focus)))
        second=work/'second.tsv'
        second.write_text(''.join(f'{d} {t}\n' for d,t in secondary))
        for wave,expected in enumerate([info['firstHash'],info['secondHash']],1):
            labels=work/f'classes-{wave}'
            result=work/f'physical-{wave}'
            proc=subprocess.run([executable,args.geometry45,groups,flag,first,second,result],
                                env={**os.environ,'W102_SELECTED_AXES':str(picked),'W102_NEXT_CLASSES':str(labels)},
                                check=True,capture_output=True,text=True)
            if not proc.stdout.splitlines()[-1].startswith('consistent ') or digest(result)!=expected:
                raise ValueError(f'different wave {wave} physical result')
            if labels.stat().st_size!=4*3481*2187:
                raise ValueError('incomplete projected classes')
            groups,flag=labels,result
        if digest(flag)!=record['physical_sha256']:
            raise ValueError('wrong native host screen input')
        args.flags_output.write_bytes(flag.read_bytes())
    receipt=dict(row=record['row'],verified=True,status='bounded',physical_sha256=record['physical_sha256'],required_lines=[])
    args.receipt_output.write_text(json.dumps(receipt)+'\n')
    print(json.dumps(dict(row=record['row'],rounds=2,pencils=len(focus),physical=record['physical_sha256'])))

if __name__=='__main__':
    main()
