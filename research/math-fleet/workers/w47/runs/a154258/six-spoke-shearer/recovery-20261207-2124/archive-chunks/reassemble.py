import hashlib,json,pathlib,sys
root=pathlib.Path(__file__).parent
output=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else root/'reassembled'
output.mkdir(parents=True,exist_ok=True)
manifest=json.loads((root/'archive-chunk-manifest.json').read_text())
for a in manifest['archives']:
    data=bytearray()
    for p in a['parts']:
        b=(root/'chunks'/p['file']).read_bytes()
        assert len(data)==p['offset'] and len(b)==p['bytes']
        assert hashlib.sha256(b).hexdigest()==p['sha256']
        assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==p['git_blob_sha1']
        data.extend(b)
    assert len(data)==a['bytes'] and hashlib.sha256(data).hexdigest()==a['sha256']
    (output/a['file']).write_bytes(data)
    print(a['file'],len(data),a['sha256'],'PASS')
