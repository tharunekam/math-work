"""Resolve one positive native aggregate request and prepare its exact clean checkout."""
import argparse
import json
import os
from pathlib import Path
import subprocess

import clean_batch as cb
import post_clean as publication

PREFIX=cb.WORKER+'/release/clean-batches/verified-requests/'

def discover(args):
    cb.need(cb.SHA.fullmatch(args.before) and cb.SHA.fullmatch(args.head) and int(args.before,16),
            'missing push comparison')
    diff=cb.git(args.control,'diff','--no-renames','--name-status','-z',args.before,args.head,'--',PREFIX)
    raw=diff.split(b'\0')[:-1]
    cb.need(len(raw)>0 and len(raw)%2==0,'no publication request in this push')
    result=[]
    for status,path in zip(raw[::2],raw[1::2]):
        path=path.decode();part=Path(path).stem
        cb.need(status==b'A' and cb.PART.fullmatch(part) and path==PREFIX+part+'.json','invalid request addition')
        data=cb.git_object(args.control,args.head,path)
        doc=json.loads(data)
        cb.need(set(doc)=={'part','fork_commit','clean_marker_commit','run','artifact'} and doc['part']==part
            and cb.SHA.fullmatch(doc['fork_commit']) and cb.SHA.fullmatch(doc['clean_marker_commit'])
            and all(type(doc[k]) is int and doc[k]>0 for k in ('run','artifact')),'invalid native request')
        result.append({'part':part,'file':path})
    cb.output('matrix',{'include':result})

def fetch(request_file, working, out):
    doc=json.loads(request_file.read_bytes())
    part=doc['part'];cb.need(cb.PART.fullmatch(part) and part==request_file.stem,'wrong part')
    for field in ('fork_commit','clean_marker_commit'):cb.need(cb.SHA.fullmatch(doc[field]),'invalid Git object ID')
    cb.need(all(type(doc[k]) is int and doc[k]>0 for k in ('run','artifact')),'invalid GitHub IDs')
    marker_path=cb.REQUESTS+part+'.json';marker=out/(part+'.json')
    out.mkdir(parents=True,exist_ok=True)
    marker.write_bytes(publication.immutable_file(doc['clean_marker_commit'],marker_path))
    m=cb.marker(marker)
    cb.need(m['part']==part and m['fork_commit']==doc['fork_commit'],'different original checker request')
    meta=publication.gh_json(f'repos/{publication.ACCOUNT}/actions/artifacts/{doc["artifact"]}')
    cb.need(meta['workflow_run']['id']==doc['run'] and not meta['expired'] and
            meta['name']=='w113-clean-'+part+'-'+m['fork_commit']+'-verified','missing accepted native batch')
    registry=json.loads(publication.immutable_file(m['registration_commit'],m['registration_index']))
    cb.need(registry['batch']['id']==part and cb.SHA.fullmatch(registry['checker_base']),'invalid registered checker')
    paths=registry['batch']['paths']
    cb.need(0<len(paths)<=200 and all(cb.PATH.fullmatch(p) for p in paths),'bad planned sources')
    working.mkdir(parents=True,exist_ok=True)
    cb.git(working,'init','--quiet')
    cb.git(working,'remote','add','origin','https://github.com/'+cb.FORK+'.git')
    cb.git(working,'fetch','--no-tags','--depth=2','--filter=blob:none','origin',m['fork_commit'])
    cb.git(working,'fetch','--no-tags','--depth=1','--filter=blob:none','https://github.com/'+cb.UPSTREAM+'.git',registry['checker_base'])
    sparse=set(paths)|set(cb.stock.FILES)|{p for t in paths for p in cb.reductions(t)}
    subprocess.run(['git','-C',str(working),'sparse-checkout','set','--no-cone','--stdin'],
        input=''.join('/'+p+'\n' for p in sorted(sparse)).encode(),check=True)
    cb.git(working,'checkout','--quiet','--detach',m['fork_commit'])
    zipped=out/'original.zip'
    with zipped.open('wb') as f:
        subprocess.run(['gh','api',f'repos/{publication.ACCOUNT}/actions/artifacts/{doc["artifact"]}/zip'],stdout=f,check=True,timeout=800)
    return marker,zipped,doc

def run(args):
    marker,packed,doc=fetch(args.request,args.fork,args.temporary)
    publication.main(marker,args.fork,doc['run'],doc['artifact'],packed,args.output,args.worker)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);commands=parser.add_subparsers(dest='op',required=True)
    d=commands.add_parser('discover');d.add_argument('control',type=Path);d.add_argument('before');d.add_argument('head')
    r=commands.add_parser('run')
    for key in ('request','fork','temporary','output','worker'):r.add_argument(key,type=Path)
    args=parser.parse_args()
    if args.op=='discover':discover(args)
    else:run(args)
