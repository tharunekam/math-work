from pathlib import Path
from collections import Counter
import json, math

def pack(fields, width):
    return sum(v << (width*i) for i,v in enumerate(fields))

def cache(keys):
    keys=sorted(set(keys));n=len(keys)
    for slots in range(max(3,n*3//2),n*3+20):
        for buckets in range(max(2,n//3),max(4,n)):
            bins=[[] for _ in range(buckets)]
            for p in keys: bins[p%buckets].append(p)
            if any(len({(p//buckets)%slots for p in b}) != len(b) for b in bins):continue
            salt=[0]*buckets;out=[0]*slots
            for j in sorted(range(buckets),key=lambda j:-len(bins[j])):
                if not bins[j]:continue
                for s in range(slots):
                    at=[((p//buckets)+s)%slots for p in bins[j]]
                    if all(out[i]==0 for i in at):
                        salt[j]=s
                        for i,p in zip(at,bins[j]):out[i]=p
                        break
                else:break
            else:
                sb=max(salt).bit_length(); kb=max(keys).bit_length()
                values=sum((pow(3,p-1,p)==1)<<i for i,p in enumerate(out) if p)
                return [buckets,slots,sb,kb,pack(salt,sb),pack(out,kb),values],out
    raise RuntimeError('failed hash')

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('profile');p.add_argument('name');p.add_argument('--count',type=int,default=256)
    args=p.parse_args(); counts=Counter()
    for l in Path(args.profile).read_text().splitlines():
        if l.startswith('POW '):counts[int(l.split()[1])]+=1
    keys=sorted(counts,key=lambda k:counts[k]*k.bit_length(),reverse=True)[:args.count]
    fields,stored=cache(keys)
    text='import BaseThreeCache\nnamespace E1052H3Ced9.Computation\n'
    text+=f'def {args.name} : Cache := ⟨'+','.join([str(x) for x in fields[:4]]+[hex(x) for x in fields[4:]])+'⟩\n'
    text+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\n'
    text+=f'theorem {args.name}_checked : checked {args.name} = true := by decide +kernel\n'
    text+=f'#print axioms {args.name}_checked\nend E1052H3Ced9.Computation\n'
    Path(args.name+'.lean').write_text(text)
    receipt={'entries':len(keys),'fields_first4':fields[:4],'source_bytes':len(text),'calls':sum(counts.values()),'covered_calls':sum(counts[p] for p in keys),'keys':keys}
    Path(args.name+'.json').write_text(json.dumps(receipt,indent=2));print({k:v for k,v in receipt.items() if k!='keys'})
