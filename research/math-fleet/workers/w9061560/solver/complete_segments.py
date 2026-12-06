"""Join four fully written subtrees; independently resolve each finite-round residual."""
import hashlib,json,subprocess,sys,time
from pathlib import Path
from compact_parallel import extent
def run(prefix,rounds):
    d=Path(prefix+'.segments');out=Path(prefix);root=d.parent;start=time.monotonic();results=[]
    for i in range(4):
        f=d/f'{i}.out'
        while True:
            if f.is_file():
                data=f.read_bytes()
                if data and len(data)==2*(data.count(255)+data.count(254))-1:
                    try:
                        assert extent(data.replace(bytes([254]),bytes([255])),0)==len(data)
                        break
                    except (IndexError,AssertionError):pass
            if time.monotonic()-start>3600:raise TimeoutError(f)
            time.sleep(4)
        missing=data.count(254)
        if missing:
            new=d/f'{i}.refined'
            msg=subprocess.check_output([str(root/'refine'),str(d/f'{i}.units'),str(f),str(new),*map(str,rounds)],text=True)
            data=new.read_bytes()
        else:msg='Every terminal lane in this part passed the selected propagation rounds.'
        assert extent(data,0)==len(data)
        results.append((data,dict(part=i,missing_before_refinement=missing,entry_count=len(data),sha256=hashlib.sha256(data).hexdigest(),msg=msg.strip())))
    parts=[b for b,r in results]
    messages=[r for b,r in results]
    tree=bytes([56,62])+parts[0]+parts[1]+bytes([58])+parts[2]+parts[3];assert extent(tree,0)==len(tree)
    if out.exists():assert out.read_bytes()==tree
    else:
        tmp=out.with_suffix('.tmp');tmp.write_bytes(tree);tmp.replace(out)
    summary=dict(rounds=rounds,parts=messages,final_entries=len(tree),terminal_lanes=tree.count(255),unresolved=tree.count(254),final_sha256=hashlib.sha256(tree).hexdigest())
    (root/(out.name+'.complete.json')).write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:summary[k] for k in summary if k!='parts'}))
if __name__=='__main__':run(sys.argv[1],list(map(int,sys.argv[2:])))
