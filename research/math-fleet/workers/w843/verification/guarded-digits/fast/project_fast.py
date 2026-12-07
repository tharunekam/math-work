"""Convert all cutoff-139 weighted leaves, retaining every original public statement and top-level theorem."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import argparse,json,re

ORIGINAL='11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2'
MODULES=['PackedRows','PackedCover','PackedCyclic','CyclicCover','GuardedDigits','GuardedCover','FastGuard']
HEADERS=re.compile(r'(?m)^theorem (\w+) : BlockedFromPrimes \[.*?\] :=')


def digest(data):
    return sha256(data).hexdigest()


def convert(source):
    s=source.decode()
    first=s.index('private def ')
    end=s.rindex('end Fleet687.Exact139')
    pre=s[:first]
    assert pre.count('import Spec139\n')==1
    body=s[first:end]
    blocks=[q for q in re.split(r'(?=^private def \w+_phase : Profile :=)',body,flags=re.M) if q]
    assert ''.join(blocks)==body
    converted=[]
    public=HEADERS.findall(s)
    assert len(blocks)==len(public) and len(set(public))==len(public)
    for block,theorem in zip(blocks,public,strict=True):
        m=re.search(r'_sites : Profile := \[(.*?)\]',block)
        pairs=[(int(n),int(w)) for n,w in re.findall(r'\((\d+),(\d+)\)',m[1])]
        assert ', '.join(f'({n},{w})' for n,w in pairs)==m[1]
        total=sum(w for _,w in pairs)
        bits=total.bit_length()+1
        assert all(1<=n<=414 for n,_ in pairs) and 1<bits<=21
        packed=sum(w<<(bits*n) for n,w in pairs)
        assert block.count(': BucketOK ')==1 and block.count('(leafOK_of_bucketOK _ _ _ ')==1
        changed=block.replace(': BucketOK ',f': Fleet687.PackedRows.fastCyclicOK {bits-1} {hex(packed)} spec ')
        converted.append(changed.replace('(leafOK_of_bucketOK _ _ _ ','(Fleet687.PackedRows.leaf_of_fast_cyclic _ _ _ '))
    out=pre.replace('import Spec139\n','import Spec139\nimport FastGuard\n')+''.join(converted)+s[end:]
    for name in public:
        token='#print axioms Fleet687.Exact139.'+name+'\n'
        if token not in out:out+='\n'+token
    assert [m[0] for m in HEADERS.finditer(out)]==[m[0] for m in HEADERS.finditer(s)]
    return out.encode(),['Fleet687.Exact139.'+n for n in public]


def save(path,obj):
    path.write_text(json.dumps(obj,indent=2)+'\n',encoding='utf-8',newline='\n')


def project(original, manifest, helpers, summary, generated=None):
    pins={r['module']:r for r in json.loads(manifest.read_bytes())['rows']}
    assert len(pins)==1500 and digest(original.read_bytes())==ORIGINAL
    rows=[];leaves=0;public_count=0
    if generated:generated.mkdir(parents=True,exist_ok=False)
    with ZipFile(original) as z:
        assert z.testzip() is None
        original_names=z.read('sources/modules.txt').decode().splitlines()
        assert len(original_names)==len(pins) and set(original_names)==set(pins)
        original_contract=json.loads(z.read('contract.json'))
        assert original_contract==json.loads(z.read('sources/declarations.json'))
        assert sum(map(len,original_contract.values()))==118
        contract=original_contract.copy()
        names=['WeightedCover',*MODULES,*[n for n in original_names if n!='WeightedCover']]
        assert len(names)==len(set(names))==1507
        for i,name in enumerate(names):
            if name in MODULES:
                src=(helpers/(name+'.lean')).read_bytes()
                pubs=re.findall(r'^#print axioms (\w+)$',src.decode(),re.M)
                assert pubs
                contract[name]=['Fleet687.PackedRows.'+s for s in pubs]
                old=None
            else:
                orig=z.read('sources/'+name+'.lean');old=digest(orig)
                assert old==pins[name]['sha256']
                if re.fullmatch(r'Kernel139P\d{3}L\d+',name):
                    src,pubs=convert(orig)
                    contract[name]=list(dict.fromkeys([*original_contract.get(name,[]),*pubs]))
                    leaves+=1;public_count+=len(pubs)
                else:src=orig
            assert not re.search(rb'\b(sorry|admit|axiom|sorryAx|native_decide)\b',src)
            if generated:(generated/(name+'.lean')).write_bytes(src)
            rows.append({'module':name,'old_sha256':old,'result_sha256':digest(src),'bytes':len(src)})
        assert names[-1]=='Exact139' and public_count==16502
        for n in ('WeightedCover','Transport','Spec139','SevenCases139','Bounds139','Exact139'):
            assert next(r for r in rows if r['module']==n)['result_sha256']==pins[n]['sha256']
        if generated:
            (generated/'modules.txt').write_text('\n'.join(names)+'\n',encoding='utf-8',newline='\n')
            save(generated/'declarations.json',contract)
    result={'original_zip_sha256':ORIGINAL,'source_manifest_sha256':digest(manifest.read_bytes()),
            'modules':len(rows),'rewritten_leaf_modules':leaves,'verified_public_header_identities':public_count,
            'expected_kernel_reports':sum(map(len,contract.values())),'unchanged_original_modules':len(pins)-leaves,
            'expected_endpoint':'Fleet687.Exact139.exact_on_interval','rows':rows}
    save(summary,result)
    print({k:v for k,v in result.items() if k!='rows'},flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for k in ['original','manifest','helpers','summary']:parser.add_argument(k,type=Path)
    parser.add_argument('--generated',type=Path)
    project(**vars(parser.parse_args()))
