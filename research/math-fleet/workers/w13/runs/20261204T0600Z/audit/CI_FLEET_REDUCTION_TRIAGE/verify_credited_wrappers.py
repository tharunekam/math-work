#!/usr/bin/env python3
"""Verify complete historical inclusion, in order. Requires original Git blobs in repo or --blob-dir."""
import argparse,hashlib,json,pathlib,subprocess

def run():
    ap=argparse.ArgumentParser();ap.add_argument('--repo',type=pathlib.Path);ap.add_argument('--blob-dir',type=pathlib.Path)
    args=ap.parse_args()
    if not args.repo and not args.blob_dir:ap.error('pass --repo or --blob-dir')
    def source(digest):
        path=args.blob_dir/f'{digest}.lean' if args.blob_dir else None
        data=path.read_bytes() if path and path.exists() else subprocess.check_output(['git','-C',str(args.repo),'cat-file','blob',digest])
        assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==digest
        return [line.strip() for line in data.decode().splitlines()]
    root=pathlib.Path(__file__).resolve().parent
    for case in json.loads((root/'CREDITED_AGGREGATE_CASES.json').read_text()):
        n=case['pr'];lines=source(case['file_blob']);seen=set();cursor=0
        for part in sorted(case['original_parent_components'],key=lambda d:(d['path'].startswith('proofs/'),d['path'])):
            label=part['path'].rsplit('.',2)[-2];used=0
            for line in source(part['published_parent_blob']):
                if not line or line.startswith('import ') or line=='/-!':continue
                if label.startswith('H'):line=line.replace('OMA.solution',f'child{label[1:]}_solution' if n==150063 else f'sol_h{label[1:]}')
                idx=lines.index(line,cursor);seen.add(idx);cursor=idx+1;used+=1
            assert used==part['checked_lines']
        extra=[l for i,l in enumerate(lines) if i not in seen and l and not l.startswith('import ')]
        assert extra==case['all_residual_lines_except_imports_and_blank_lines']
        print(f'PR {n}: all prior components occur in order; {len(seen)} source lines; {len(extra)} residual non-import lines')
if __name__=='__main__':run()
