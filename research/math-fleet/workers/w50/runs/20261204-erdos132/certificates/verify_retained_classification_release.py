"""Verify the actual 111-root Actions archive and install its exact Lean import closure."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
from zipfile import ZipFile


RUN = 47545487036
RANGES = [(5359,5376),(5377,5395),(5396,5414),(5415,5433),(5434,5451),(5452,5469)]
AXIOMS = {'propext','Classical.choice','Quot.sound'}
OBJECT = re.compile(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(?:private|server))?')


def file_sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def member_sha(archive, name):
    with archive.open(name) as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def check_grade(archive, source_path, receipt_name, theorem, objects):
    grade = json.loads(archive.read(receipt_name))
    if grade['exit'] != 0 or grade['source_sha256'] != member_sha(archive, source_path):
        raise ValueError('incorrect source or exit status: ' + receipt_name)
    if '4.33.1' not in grade['lean'] or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in grade['lean']:
        raise ValueError('incorrect kernel in ' + receipt_name)
    text = grade['stdout']
    report = re.search(r"'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]", text)
    if not report or {a.strip() for a in report[1].split(',') if a.strip()} - AXIOMS:
        raise ValueError('missing theorem audit or additional axiom: ' + theorem)
    if not grade['audit'].startswith('Axiom audit passed') or 'sorryAx' in text:
        raise ValueError('unclean audit: ' + receipt_name)
    name = Path(source_path).stem + '.olean'
    if name in objects and objects[name]['sha256'] != grade['object_sha256']:
        raise ValueError('original checker object differs from closure: ' + name)
    return grade


def verified_imports(archive_path, digest, release_path, require_legacy=False):
    if not re.fullmatch(r'[0-9a-f]{64}', digest) or file_sha(archive_path) != digest:
        raise ValueError('actual ZIP differs from the supplied Actions artifact digest')
    expected = json.loads(release_path.read_text())
    with ZipFile(archive_path) as z:
        names = [p for p in z.namelist() if not p.endswith('/')]
        if len(names) != len(set(names)):
            raise ValueError('duplicate ZIP paths')
        document = json.loads(z.read('transitive-objects.json'))
        numerical = document['initial_numerical_artifacts']
        support = document['geometric_and_terminal_support_artifacts']
        if int(document['github_run']) != RUN or document['module'] != 'RetainedSixClassification' or document['import_path'] != 'imports':
            raise ValueError('wrong run or entry module')
        if sorted(numerical,key=lambda x:x['first']) != sorted(expected['numeric'],key=lambda x:x['first']):
            raise ValueError('initial arithmetic producer set changed')
        if sorted(support,key=lambda x:x['id']) != sorted(expected['support'],key=lambda x:x['id']):
            raise ValueError('initial geometric/terminal producer set changed')
        if sorted((r['first'],r['last']) for r in numerical) != RANGES or len(support) != 21:
            raise ValueError('incomplete root intervals or geometric supports')
        original = {a['first']:a for a in numerical}
        for part in document['original_numerical_source_archives']:
            a = original[part['first']]
            if (part['last'],part['zip_sha256']) != (a['last'],a['digest']) or member_sha(z,part['archive']) != a['digest']:
                raise ValueError('wrong original ordinary-source archive')
        if sorted(a['first'] for a in document['original_numerical_source_archives']) != sorted(original):
            raise ValueError('not all original source archives are present')
        actual = {n.removeprefix('imports/') for n in names if n.startswith('imports/')}
        objects = document['compiled_objects']
        if actual != set(objects) or any(not OBJECT.fullmatch(n) for n in objects):
            raise ValueError('the object inventory and actual ZIP members differ')
        for name, item in objects.items():
            path='imports/'+name
            if z.getinfo(path).file_size != item['bytes'] or member_sha(z,path) != item['sha256']:
                raise ValueError('incorrect object contents: ' + name)
        expected_intervals={f'w50-retained-bound-{lo}' for lo,_ in RANGES}
        if {a['name'] for a in document['bound_interval_artifacts']} != expected_intervals or len(document['bound_interval_artifacts']) != 6:
            raise ValueError('incorrect bound interval producer set')
        interval_sources = {}
        for lo,hi in RANGES:
            prefix=f'KeptSix{lo}To{hi}'
            manifest=json.loads(z.read(f'interval-source/{prefix}-manifest.json'))
            if manifest['roots'] != list(range(lo,hi+1)) or manifest['range'] != [lo,hi]:
                raise ValueError('incomplete bound interval: ' + prefix)
            for leaf,h in manifest['source_sha256'].items():
                if member_sha(z,'interval-source/'+leaf) != h:
                    raise ValueError('incorrect bound proof source: ' + leaf)
            if prefix+'Interval.olean' not in objects:
                raise ValueError('missing compiled interval: ' + prefix)
            interval_sources[prefix]=manifest['source_sha256']
        main=check_grade(z,'RetainedSixClassification.lean','RetainedSixClassification.checked.json',
                         'Erdos132.Coverage.RetainedSixClassification.classify',objects)
        clean=check_grade(z,'RetainedSixImportAudit.lean',document['clean_import'],
                          'Erdos132.Coverage.RetainedSixImportAudit.check',objects)
        legacy=document['traditional_import']
        if require_legacy and legacy is None:raise ValueError('this release has only the modular import audit')
        if legacy:
            check_grade(z,'RetainedSixLegacyAudit.lean',legacy,'Erdos132.Coverage.RetainedSixLegacyAudit.check',objects)
        return {'run':RUN,'artifact_sha256':digest,'main_source_sha256':main['source_sha256'],
                'kernel':main['lean'],'main_axioms':main['stdout'].splitlines(),'modular_audit':clean['stdout'].splitlines(),
                'traditional_audit':legacy,'interval_sources':interval_sources,'imports':objects}


def install(archive_path, entries, directory):
    directory.mkdir(parents=True,exist_ok=True)
    with ZipFile(archive_path) as z:
        for name,record in entries.items():
            final=directory/name
            if final.exists():
                if file_sha(final)!=record['sha256']:raise ValueError('different installed module: ' + name)
                continue
            with tempfile.NamedTemporaryFile(dir=directory,delete=False) as f:
                tmp=Path(f.name)
                with z.open('imports/'+name) as src:
                    while block:=src.read(1048576):f.write(block)
            try:
                if file_sha(tmp)!=record['sha256']:raise ValueError('object changed during extraction')
                try:os.link(tmp,final)
                except FileExistsError:
                    if file_sha(final)!=record['sha256']:raise
            finally:tmp.unlink(missing_ok=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('zip',type=Path)
    ap.add_argument('sha256',help='SHA-256 from the GitHub artifact API')
    ap.add_argument('--release',type=Path,default=Path(__file__).resolve().parent/'kept-six-binding-release.json')
    ap.add_argument('--imports',type=Path,help='optional destination for checked modules')
    ap.add_argument('--receipt',type=Path)
    ap.add_argument('--require-traditional-import',action='store_true')
    a=ap.parse_args()
    result=verified_imports(a.zip,a.sha256.removeprefix('sha256:'),a.release,a.require_traditional_import)
    if a.imports:install(a.zip,result['imports'],a.imports)
    if a.receipt:a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(result['main_axioms'][0]);print(len(result['imports']),'checked transitive compiled files; exit status 0')


if __name__=='__main__':main()
