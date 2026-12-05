"""Bind a hosted research result to the source tree and report clean and diagnostic outcomes."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile
from urllib.request import Request, urlopen

ROOT = 'research/math-fleet/workers/w154/'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
ALLOWED = {'propext','Classical.choice','Quot.sound'}


def check(valid, message):
    if not valid:
        raise ValueError(message)


def named_axioms(line):
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
    return None if not m else (m[1], [] if not m[2] else m[2].split(', '))


def replay(repo, archive, revision, digest):
    def read(name):
        path=ROOT+name
        oid=subprocess.check_output(['git','-C',str(repo),'rev-parse',revision+':'+path],text=True).strip()
        local=subprocess.run(['git','--no-lazy-fetch','-C',str(repo),'cat-file','blob',oid],capture_output=True)
        if local.returncode==0:
            data=local.stdout
        else:
            request=Request('https://raw.githubusercontent.com/tharunekam/math-work/'+revision+'/'+path,
                            headers={'User-Agent':'research-source-receipt/1'})
            with urlopen(request,timeout=30) as response:
                data=response.read()
        check(sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==oid,'Git blob mismatch: '+path)
        return data
    check(sha256(archive.read_bytes()).hexdigest()==digest, 'Artifact digest mismatch')
    with ZipFile(archive) as z:
        raw=read('forest/research-suite.json')
        check(z.read('research-suite.json')==raw, 'Research tree manifest differs')
        manifest=json.loads(raw)
        report=json.loads(z.read('helper-receipt.json'))
        lean=z.read('lean-version.txt').decode().strip()
        check(report['commit']==revision and report['formal_conjectures']==FORMAL and
              report['mathlib']==MATHLIB and 'version 4.33.1' in lean and LEAN in lean and
              report['lean']['output'].strip()==lean and report['lean']['exit']==0,'Toolchain mismatch')
        packages=dict(l.split('\t') for l in z.read('packages.tsv').decode().splitlines())
        check(packages['mathlib']==MATHLIB,'Dependency mismatch')
        files=report['files']
        wanted={Path(r['file']).name:r['theorems'] for r in manifest['modules']}
        check(json.loads(z.read('declarations.json'))==wanted and set(files)==set(wanted),'Staging mismatch')
        result={'revision':revision,'archive_sha256':digest,'canonical_base':manifest['canonical_base'],
                'formal':FORMAL,'mathlib':MATHLIB,'lean':lean,'clean':{},'compiled_with_diagnostics':{},
                'compiler_failures':{}}
        for row in manifest['modules']:
            name=Path(row['file']).name
            record=files[name]
            check(sha256(read(row['file'])).hexdigest()==row['sha256']==record['sha256'],name+' source mismatch')
            compiled=record['compile']['exit']==0
            diagnostics=record['compile']['output'].strip()
            audit=record.get('audit',{})
            lines=[l.strip() for l in audit.get('output','').splitlines() if l.strip()]
            parsed=[v for l in lines for v in [named_axioms(l)] if v]
            exact=compiled and audit.get('exit')==0 and [n for n,_ in parsed]==row['theorems'] and all(
                set(ax)<=ALLOWED for _,ax in parsed)
            clean=exact and not diagnostics and len(parsed)==len(lines)
            check(record['passed']==clean,name+' inconsistent pass flag')
            if clean:
                result['clean'][name]=dict(parsed)
            elif exact:
                result['compiled_with_diagnostics'][name]={'axioms':dict(parsed),'messages':
                    list(filter(None,[diagnostics]+[l for l in lines if not named_axioms(l)]))}
            else:
                result['compiler_failures'][name]=(diagnostics or audit.get('output','')).splitlines()[0]
        return result


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('repo',type=Path);a.add_argument('archive',type=Path);a.add_argument('revision');a.add_argument('sha256')
    args=a.parse_args();print(json.dumps(replay(args.repo,args.archive,args.revision,args.sha256),indent=2))
