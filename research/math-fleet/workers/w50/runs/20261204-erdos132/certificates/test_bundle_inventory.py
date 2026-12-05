"""Run with python test_bundle_inventory.py."""
import tempfile
import pathlib
import hashlib
from w50_inventory import verify_inventory
n=0
for case in ['good','nested','extra','missing','tamper','duplicate','escape','absolute','alias','self','empty','malformed','symlink']:
    with tempfile.TemporaryDirectory() as tmp:
        root=pathlib.Path(tmp); name='x.olean' if case!='nested' else 'sub/x.olean'; f=root/name
        f.parent.mkdir(parents=True,exist_ok=True); f.write_bytes(b'checked')
        h=hashlib.sha256(b'checked').hexdigest(); l=f'{h}  {name}\n'; ledger=root/'SHA256SUMS'
        if case=='extra': (root/'rogue.olean').write_bytes(b'bad')
        if case=='missing': f.unlink()
        if case=='tamper': f.write_bytes(b'bad')
        if case=='duplicate': l+=l
        if case=='escape': l=f'{h}  ../x.olean\n'
        if case=='absolute': l=f'{h}  /x.olean\n'
        if case=='alias': l=f'{h}  ./x.olean\n'
        if case=='self': l=f'{h}  SHA256SUMS\n'
        if case=='empty': l=''
        if case=='malformed': l='bad\n'
        if case=='symlink': (root/'extra').symlink_to(f)
        ledger.write_text(l)
        try:
            result=verify_inventory(root)
            assert case in ('good','nested') and result==1
        except ValueError:
            assert case not in ('good','nested'),case
        n+=1
print(f'{n} cases passed: 2 accepted, 11 rejected')
