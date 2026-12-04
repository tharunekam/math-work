"""Verify a low 17-by-17 corner and all shared-tile signatures without corner clauses."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile,time,zlib
from corner_cert import check
from signature_planes import decode

def main():
    weight,language,out=map(Path,sys.argv[1:]);start=time.monotonic()
    corner=check(weight,14)
    possible=corner['pairs']
    assert len(possible)==4 and all(len(p)==2 for p in possible)
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp);pairs=work/'pairs';solver=work/'enumerate';rows=work/'relations'
        pairs.write_text(''.join(f'{a} {b}\n' for a,b in possible))
        subprocess.run(['g++','-std=c++20','-O2','-Wall','-Wextra','-Werror',
                       str(Path(__file__).with_name('q2552_row.cpp')),'-o',str(solver)],check=True)
        result=subprocess.run([str(solver),str(pairs),str(rows)],check=True,capture_output=True,text=True)
        raw=rows.read_bytes();computed=[tuple(map(int,s.split())) for s in raw.splitlines()]
    encoded=language.read_bytes()
    frozen=decode(zlib.decompress(encoded))
    assert computed==frozen and len(computed)==27194
    digest=hashlib.sha256(raw).hexdigest()
    assert digest=='56f79a7f3609358a70ce2a249e58ba15f19e1d2010d9e6c93f58ef33c2fc8e54'
    stats=[list(map(int,r.split())) for r in result.stdout.splitlines()]
    data=dict(open_square=corner,relation_rows=len(computed),relation_sha256=digest,
         shared_tile_sets=len({j for _,_,j in computed}),low_solver_stats=stats,
         solver_stat_order=['holeA','holeB','complete_paths','forward_arcs','viable_arcs','cumulative_signatures'],
         signature_bytes=len(encoded),signature_sha256=hashlib.sha256(encoded).hexdigest(),
         packet_bytes=weight.stat().st_size+len(encoded),wall_seconds=time.monotonic()-start)
    out.write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data))
if __name__=='__main__':main()
