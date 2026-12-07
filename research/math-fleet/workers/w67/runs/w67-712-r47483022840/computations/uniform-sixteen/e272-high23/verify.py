"""Full high fourteen-point parent cut for the H23 fifteen-point residual."""
from pathlib import Path
import collections,gzip,hashlib,json,subprocess,tempfile
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(list(map(str,args)),check=True,capture_output=True,**kw)
def main():
    with tempfile.TemporaryDirectory()as space:
        p=Path(space)
        run(['cc','-O3','-mpopcnt',R/'joint-filter.c','-o',p/'filter'])
        run(['c++','-O3','-std=c++20',R/'conflicts.cpp','-o',p/'orient'])
        run(['c++','-O3','-std=c++20',R/'restore.cpp','-o',p/'restore'])
        old=gzip.decompress((R/'ordinary219.gz').read_bytes());assert old.count(b'\n')==34458
        q=run([p/'filter',14,62,23],input=old);assert q.stdout.count(b'\n')==1833
        (p/'words').write_bytes(q.stdout)
        r=run([p/'orient',122,p/'masks'],input=q.stdout)
        raw=(p/'masks').read_bytes();summary=collections.Counter()
        for l in raw.splitlines():
            d=[int(x).bit_count()for x in l.split()[1:]]
            summary[sum(d),145-sum(x*(x-1)//2 for x in d)]+=1
        assert summary=={(66,21):39180}
        v=run([p/'restore',p/'words',p/'masks',p/'children'])
        assert v.stdout==b'rows=39180 incoming=35397 outgoing=76099 repairs=356115 valid=0 distinct_words=0\n'
        assert not(p/'children').read_bytes()
        print(json.dumps(dict(roster_sha256=hashlib.sha256(old).hexdigest(),filter=q.stderr.decode().strip(),
          selected_sha256=hashlib.sha256(q.stdout).hexdigest(),directions_sha256=hashlib.sha256(raw).hexdigest(),
          direction_statistics_sha256=hashlib.sha256(r.stdout).hexdigest(),
          directed_assignments=39180,arcs=66,holes=21,extension=v.stdout.decode().strip()),indent=2))
if __name__=='__main__':main()
