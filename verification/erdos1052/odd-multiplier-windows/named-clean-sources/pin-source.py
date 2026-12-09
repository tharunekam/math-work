"""Materialize a pinned Git blob without platform newline translation.
Run inside the clean, checked-out candidate commit; reject non-newline changes.
"""
import hashlib,json,subprocess,sys
from pathlib import Path

def run(*args):
    return subprocess.check_output(['git',*args])

def pin(file, blob, sha):
    p=Path(file)
    if run('rev-parse','HEAD:'+file).decode().strip()!=blob:
        raise ValueError('HEAD blob mismatch')
    raw=run('cat-file','blob',blob)
    if hashlib.sha256(raw).hexdigest()!=sha:
        raise ValueError('pinned blob SHA256 mismatch')
    actual=p.read_bytes()
    before=hashlib.sha256(actual).hexdigest()
    if actual!=raw:
        if actual.replace(b'\r\n',b'\n')!=raw:
            raise ValueError('checkout differs by more than CRLF translation')
        p.write_bytes(raw)
    after=hashlib.sha256(p.read_bytes()).hexdigest()
    if after!=sha or run('hash-object','--no-filters',file).decode().strip()!=blob:
        raise ValueError('raw materialization mismatch')
    # Refresh only this path's stat cache; prove the staged tree is unchanged.
    # Git can report a CRLF-to-LF rewrite as dirty even with identical blob bytes.
    if actual!=raw:
        run('add','--',file)
        if run('rev-parse',':'+file).decode().strip()!=blob:
            raise ValueError('index blob mismatch after refresh')
        if run('diff','--cached','--name-only'):
            raise ValueError('staged content changed')
    return {'file':file,'blob':blob,'bytes':len(raw),'checkout_sha256_before':before,'checkout_sha256_after':after,'normalized_crlf':actual!=raw}

if __name__=='__main__':
    print(json.dumps(pin(*sys.argv[1:])))
