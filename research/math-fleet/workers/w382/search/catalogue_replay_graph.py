"""Produce a second, purely resolution-based refutation from the pinned LRAT proof."""
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

from rup_resolution import convert


def main(cnf,solver,reference,output,archive):
    old=json.loads(reference.read_bytes())
    assert sha256(cnf.read_bytes()).hexdigest()==old["cnf_sha256"]
    fd=os.memfd_create("catalogue-lrat-for-resolution",flags=0)
    try:
        path=Path(f"/proc/self/fd/{fd}")
        run=subprocess.run([solver,*old["solver_options"],cnf,path],pass_fds=(fd,),capture_output=True)
        assert run.returncode==20 and b"s UNSATISFIABLE" in run.stdout
        with path.open("rb") as stream:
            digest=sha256()
            for chunk in iter(lambda:stream.read(1024*1024),b""):digest.update(chunk)
        assert digest.hexdigest()==old["raw_sha256"]
        chains,result=convert(cnf,path)
    finally:
        os.close(fd)
    raw=sha256()
    archive_fd=os.memfd_create("resolution-graph",flags=0)
    with os.fdopen(archive_fd,"wb",closefd=False) as file:
        with gzip.GzipFile(filename="",mode="wb",fileobj=file,mtime=0,compresslevel=4) as packed:
            for chain in chains:
                line=(json.dumps(chain,separators=(",",":"))+"\n").encode()
                raw.update(line)
                packed.write(line)
    size=os.fstat(archive_fd).st_size
    compressed=os.pread(archive_fd,size,0)
    os.close(archive_fd)
    result.update(formula=old["cnf_sha256"],lrat=old["raw_sha256"],resolution_jsonl_sha256=raw.hexdigest(),
        archive_bytes=size,archive_sha256=sha256(compressed).hexdigest(),kernel_verified=False)
    output.write_text(json.dumps(result,indent=2)+"\n")
    if archive is not None and os.statvfs(archive.parent).f_bavail*os.statvfs(archive.parent).f_bsize>size+2500000:
        archive.write_bytes(compressed)
    print(json.dumps(result),flush=True)


if __name__=="__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
