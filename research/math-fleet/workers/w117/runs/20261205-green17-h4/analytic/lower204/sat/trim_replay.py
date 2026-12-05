"""Backslice a positive-hint LRAT refutation from its final empty clause and replay it."""
from pathlib import Path
import argparse, hashlib, json, lzma, mmap, time

def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as stream:
        while chunk:=stream.read(1024*1024):h.update(chunk)
    return {'bytes':p.stat().st_size,'sha256':h.hexdigest()}

def trim(raw, out, base):
    need=set();back=[];inputs=set();hints=0;derived=0;empty=None
    with raw.open('rb') as stream, mmap.mmap(stream.fileno(),0,access=mmap.ACCESS_READ) as proof:
        end=len(proof)
        while end:
            start=proof.rfind(b'\n',0,end-1)+1
            tokens=proof[start:end].split()
            prior=end;end=start
            if not tokens or tokens[1]==b'd':continue
            ident=int(tokens[0]);derived+=1
            if empty is None:
                assert tokens[1]==b'0'
                empty=ident;need.add(ident)
            if ident not in need:continue
            need.remove(ident);cut=tokens.index(b'0',1);assert tokens[-1]==b'0'
            for value in tokens[cut+1:-1]:
                h=int(value);assert 0<h<ident
                if h<=base:inputs.add(h)
                else:need.add(h)
                hints+=1
            back.append((start,prior))
        assert not need
        with out.open('wb') as result:
            for start,end in reversed(back):result.write(proof[start:end])
    return {'derived_total':derived,'retained_steps':len(back),'hints':hints,'retained_original':len(inputs),'empty_id':empty}

def replay(cnf,proof):
    with cnf.open('rb') as f:
        mark,kind,nvar,nbase=f.readline().split();assert (mark,kind)==(b'p',b'cnf')
        nvar,nbase=int(nvar),int(nbase);db=[None]
        for line in f:
            clause=list(map(int,line.split()));assert clause.pop()==0 and all(0<abs(x)<=nvar for x in clause)
            db.append(clause)
        assert len(db)==nbase+1
    assigned=[0]*(nvar+1);steps=clues=0;empty=None
    with proof.open('rb') as f:
        for line in f:
            record=list(map(int,line.split()));id=record[0];cut=record.index(0,1)
            assert id>=len(db) and record[-1]==0 and empty is None
            c=record[1:cut];touched=[];conflict=False
            for x in c:
                j=abs(x);val=-1 if x>0 else 1;assert 0<j<=nvar and assigned[j] in (0,val)
                assigned[j]=val;touched.append(j)
            for h in record[cut+1:-1]:
                assert 0<h<len(db) and db[h] is not None
                clues+=1
                if conflict:continue
                unassigned=0;unit=0
                for x in db[h]:
                    val=assigned[abs(x)]
                    if val==0:unassigned+=1;unit=x
                    else:assert (val>0)!=(x>0),(id,h,'already satisfied')
                assert unassigned<=1,(id,h,'non-unit')
                if unassigned==0:conflict=True;continue
                j=abs(unit);assigned[j]=1 if unit>0 else -1;touched.append(j)
            assert conflict,(id,'no conflicting hint')
            db.extend([None]*(id-len(db)));db.append(c)
            for j in touched:assigned[j]=0
            steps+=1
            if not c:empty=id
    assert empty is not None
    return {'verified_steps':steps,'verified_positive_hints':clues,'verified_empty_id':empty,'variables':nvar,'original_clauses':nbase}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('stem',type=Path);p.add_argument('destination',type=Path);o=p.parse_args()
    cnf=o.stem.with_suffix('.cnf');raw=o.stem.with_suffix('.lrat');pr=o.stem.with_suffix('.trim.lrat')
    with cnf.open() as f:nbase=int(f.readline().split()[3])
    started=time.monotonic();slices=trim(raw,pr,nbase);print(slices,flush=True)
    result=replay(cnf,pr);assert result['verified_steps']==slices['retained_steps'] and result['verified_empty_id']==slices['empty_id']
    o.destination.mkdir(parents=True,exist_ok=True)
    zipped=o.destination/(o.stem.name+'.trim.lrat.xz')
    with pr.open('rb') as src,lzma.open(zipped,'wb',preset=3) as dest:
        while buf:=src.read(1024*1024):dest.write(buf)
    out={'input':digest(cnf),'full_lrat':digest(raw),'trimmed_lrat':digest(pr),'compressed_lrat':digest(zipped),'trim':slices,'replay':result,'elapsed_seconds':round(time.monotonic()-started,2)}
    (o.destination/(o.stem.name+'-lrat.json')).write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
