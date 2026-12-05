"""Regenerate, pack, or unpack the two modular index certificates."""
from pathlib import Path
import gzip,json,subprocess,sys

period_multipliers=[8,27,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
modes=[('',2520,65536,'pell-indices2520.json'),('wide-',27720,262144,'pell-indices27720.json')]
files=[p+f'index-factor-{k}.json' for p,_,_,_ in modes for k in period_multipliers]
mode=sys.argv[1]
if mode=='pack':
    data={name:json.loads(Path(name).read_text()) for name in files}
    with gzip.GzipFile('index-periods.json.gz','wb',mtime=0) as f:f.write((json.dumps(data,separators=(',',':'))+'\n').encode())
elif mode=='unpack':
    with gzip.open('index-periods.json.gz','rt') as f:data=json.load(f)
    assert set(data)==set(files)
    for name in files:Path(name).write_text(json.dumps(data[name],separators=(',',':'))+'\n')
elif mode=='generate':
    for prefix,L,H,out in modes:
        with open(out,'w') as f:subprocess.run(['./pell-indices',str(L),str(H),'6000' if prefix else '4000'],stdout=f,check=True)
        d=json.loads(Path(out).read_text());basis=prefix+'index-basis.txt'
        Path(basis).write_text(''.join(f'{x} {g}\n' for x,c,g,i in d['survivors'] if x!=24))
        for k in period_multipliers:subprocess.run(['./refine-index',str(L*k),'20000',basis,prefix+f'index-factor-{k}.json'],check=True)
    with open('pell-indices-widebase.json','w') as f:subprocess.run(['./pell-indices','2520','262144','4000'],stdout=f,check=True)
else:raise SystemExit('choose generate, pack, or unpack')
