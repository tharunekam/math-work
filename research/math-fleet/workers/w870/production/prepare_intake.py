"""Append a single W870 proof to the actual publisher manifest after the accepted clean-fork verdict and independent source review."""
import argparse,hashlib,json
from pathlib import Path

def read(path):return json.loads(path.read_bytes())
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def blob(path):
 b=path.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('manifest',type=Path);p.add_argument('receipt_commit');p.add_argument('out',type=Path);args=p.parse_args()
 d=Path(__file__).resolve().parent; binding=read(d/'fork-check.json');k=binding['target'];sp=binding['path'];cert=d/'solve'/sp;r1=d/'accepted/initial';r2=d/'accepted/fork'
 review=read(d.parent/'w870-independent/semantic.json');assert review['target']==k and review['source_sha256']==binding['source_sha256'] and review['replay']=='passed' and review['empty_final'] and review['kernel_blocks']==103
 for r in ([r1] if (r1/'replay-receipt.json').is_file() else [])+[r2]:
  x=read(r/'replay-receipt.json'); assert x['source_git']==binding['source_blob'] and x['source_sha256']==binding['source_sha256'] and x['base']==binding['base']
  v=read(r/'verdict.json');assert v['ok'] and v['verdict']=='accepted' and v['file']==sp and v['target']==binding['declaration'] and v['prerequisite']==binding['parent_path']
 assert read(r2/'replay-receipt.json')['fork']==binding['head'];assert blob(cert)==binding['source_blob']
 book=read(args.manifest);assert len({x['path'] for x in book['files']})==len(book['files'])
 if any(x['path']==sp for x in book['files']):raise ValueError('Exact proof already in publisher archive')
 root='verification/oma-publication';w='research/math-fleet/workers/w870';name=root+'/receipts/'+k+'.json';rpath=r2/'verdict.json'
 item={'path':sp,'source':root+'/'+sp,'sha256':sha(cert),'receipt':name,'receipt_sha256':sha(rpath),'kind':'new proof','blob':blob(cert),
 'source_commit':'7929c44d938a7d7cf19c890efc89408be2fec6ed','source_branch':'research/math-fleet/w870','source_path':w+'/certificate/'+sp,
 'checked_against':binding['base'],'formal_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474',
 'checker_run':'https://github.com/tharunekam/math-work/actions/runs/47707551720/job/146265470391','author_worker':'w870',
 'prerequisite_path':binding['parent_path'],'prerequisite_blob':binding['parent_blob'],'verified_clean_commit':binding['head'],
 'receipt_source_commit':args.receipt_commit,'receipt_source_path':w+'/stock/47707551720/verdict.json','receipt_source_blob':blob(rpath)}
 book['files'].append(item);args.out.mkdir(exist_ok=True,parents=True);(args.out/'ready.json').write_text(json.dumps(book,indent=2,ensure_ascii=False)+'\n')
 (args.out/'row.json').write_text(json.dumps(item,indent=2)+'\n'); print(json.dumps(item))
if __name__=='__main__':main()
