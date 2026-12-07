"""Validate the graph witnesses and run an independent LRAT checker on every core."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

from check_direct_graph import audit


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path);p.add_argument('manifest',type=Path);p.add_argument('--checker',type=Path,required=True);p.add_argument('--temporary',type=Path);args=p.parse_args()
    manifest=json.loads(args.manifest.read_text());cases={r['name']:r for r in manifest['cases']}
    if len(cases)!=manifest['files'] or digest(args.archive.read_bytes())!=manifest['archive_sha256']:
        raise ValueError('unexpected archive or duplicate names')
    filenames=('case.cnf','case.lrat','witnesses.json'); expected={name+'/'+f for name in cases for f in filenames};tally=0
    with tarfile.open(args.archive,'r:gz') as tar,tempfile.TemporaryDirectory(dir=args.temporary) as scratch:
        contents=tar.getnames()
        if len(contents)!=len(expected) or set(contents)!=expected:raise ValueError('archive member mismatch')
        base=Path(scratch)
        for name,record in cases.items():
            blobs=[]
            for f in filenames:
                member=tar.getmember(name+'/'+f)
                if not member.isfile():raise ValueError('expected regular file')
                blobs.append(tar.extractfile(member).read())
            cnf,lrat,metadata=blobs
            for value,key in ((cnf,'core_cnf_sha256'),(lrat,'lrat_sha256'),(metadata,'metadata_sha256')):
                if digest(value)!=record[key]:raise ValueError(f'{name}: {key}')
            formula=base/'case.cnf';proof=base/'case.lrat';formula.write_bytes(cnf);proof.write_bytes(lrat)
            data=json.loads(metadata);counts=audit(data,formula)
            if data['case']!=record['case'] or counts!=record['core_counts'] or len(data['rows'])!=record['core_clauses']:
                raise ValueError('incorrect graph witness manifest')
            process=subprocess.run([args.checker.resolve(),formula,proof],capture_output=True,text=True,check=True)
            if 'c VERIFIED' not in process.stdout.splitlines():raise ValueError(f'{name}: missing independent certificate confirmation')
            if len(lrat.splitlines())!=record['rup_steps']:raise ValueError('RUP step count mismatch')
            tally+=len(data['rows']);print(f'{name}: {len(data["rows"])} graph clauses, {record["rup_steps"]} RUP additions; VERIFIED',flush=True)
    if tally!=manifest['core_clauses']:raise ValueError('total clause count mismatch')


if __name__=='__main__':main()
