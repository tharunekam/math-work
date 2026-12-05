"""Fingerprint every generated width-45 source while retaining only the immutable inputs."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from full import generate


class Fingerprint:
    def __init__(self):
        self.hashes={}
        self.size=0

    def write_source(self,name,text):
        assert name not in self.hashes
        raw=text.encode()
        self.hashes[name]=sha256(raw).hexdigest()
        self.size+=len(raw)


def digest(mapping):
    return sha256(json.dumps(mapping,sort_keys=True,separators=(",",":")).encode()).hexdigest()


if __name__=='__main__':
    archive,destination=map(Path,sys.argv[1:]);sink=Fingerprint();r=generate(archive.read_bytes(),sink)
    chosen=[r['inputs'][0]['module'],r['inputs'][-1]['module'],r['steps'][0]['module'],r['steps'][len(r['steps'])//2]['module'],r['steps'][-1]['module']]
    report=dict(formula_sha256=r['formula_sha256'],graph_sha256=r['graph_sha256'],operations=r['operations'],
                source_rows=r['source_count'],derived_rows=r['derived_count'],terminal_id=r['terminal_id'],
                vector_modules=len(r['vectors']),source_groups=len(r['inputs']),derivation_groups=len(r['steps']),
                generated_files=len(sink.hashes),generated_bytes=sink.size,all_sources_sha256=digest(sink.hashes),
                representative_sources={name:sink.hashes[name] for name in chosen})
    destination.write_text(json.dumps(report,indent=2)+"\n");print(json.dumps(report),flush=True)
