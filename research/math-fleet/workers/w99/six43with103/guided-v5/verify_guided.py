from pathlib import Path
import json,hashlib,pickle,sys
b=Path(__file__).resolve().parent;orig=b.parent/'w99fixed17/frontier/dual/mixed/replay-mixed.py';s=orig.read_text()
a=s.index('root=Path(');ending=s.index('files=[h.parent',a)
s=s[:a]+'''import pickle
b=Path(__file__).resolve().parent
root=b.parent/'w99fixed17/frontier'
mode='after103';h=root/'dual/mixed'/mode;seed=None;new=False;version='optimized'
source=next((b/'candidate').glob('*.lean'));src=source.read_text()
F={5,7,11,13,17,19,23,31,37,43,47,61,103,137,547}
ks={int(k):n for k,n in json.loads((h/'combined.json').read_text())['requests'].items()}
hits={w:[(p,j,((p+1)//w).bit_length()-1) for p,j in z] for w,z in pickle.loads((b/'hits.pickle').read_bytes()).items()}
'''+s[ending:]
s=s[:s.index('ks={w:k for _,w,k,_ in material')] + s[s.index('if seed:',s.index('del material')):]
s=s.replace("if len(ids)+len(child)<=240 and ((len(set(data[k][3]))==len(data[k][3]))==(len(set(data[i][3]))==len(data[i][3]))):ids=child+ids","if len(ids)+len(child)<=240 and join[k]:ids=child+ids")
a=s.index('for group,K in keydefs.items():')
s=s[:a]+"""guides=dict((int(i),int(z,16)) for i,z in re.findall(r'eval% proposeParts ck(\\d+) cl\\d+ (0x[0-9a-f]+)',src))
assert len(guides)==len(keydefs)==155
"""+s[a:]
s=s.replace("    board(arrange(idx,cutdefs[group]),cutdefs[group])","""    tape=guides[group];join={}
    def read(i):
        global tape
        join[i]=bool(tape%2);u=tape>>1;num=(u^(u+1)).bit_length()-1;tape=u>>(num+1)
        assert num==len(kids[i]),('guide',i,num,len(kids[i]))
        for c in kids[i]:
            if key_of[c] not in cutdefs[group]:read(c)
    read(idx);assert tape==0
    board(arrange(idx,cutdefs[group]),cutdefs[group])""")
s=s.replace("        actual=[]","""        # The guided Lean constructor selects precisely the first k in ascending order,
        # and treats the first omitted hit as its cutoff.
        before=sorted(p for p,*_ in xs if p<U)
        guided_v=before[nkids] if nkids<len(before) else U
        assert guided_v==V,('guided-cut',i,V,guided_v)
        actual=[]""")
s=s.replace("(h/(f'route-replay-{seed}-{version}.json' if seed else f'route-replay-{version}.json'))","(b/'guided-replay.json')")
exec(compile(s,'verified_original_replay_with_guides.py','exec'),{'__file__':str(b/'verify_guided.py'),'__name__':'__main__'})
