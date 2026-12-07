"""Filter higher-order squared-rectangle topologies against a prescribed oblong inventory.

A source tiling with squares of sizes a_i in a W by H rectangle obeys
sum a_i w_i = Hs and sum a_i h_i = Ws after deformation to a square of side s.
The identities follow by integrating lengths across the original source strips.
They imply sum a_i(2k_i+1) = s(W+H), sum ±a_i = s(H-W), and hence
s²(W-H)² ≤ mWH by Cauchy-Schwarz. Matching sorted a_i and k_i maximizes the
first sum, yielding an integer test independent of the unknown correspondence.
"""
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json,re,sys
from urllib.request import urlopen
from zipfile import ZipFile
URL='https://www.squaring.net/sq/sr/spsr/o{}spsr.bkp.zip'
CHECKSUMS={17:'6b09d6f1d6d1ff0fa2fa449cdfe08da8c0c06e4b36728d83ad234c0d10598f91',18:'8b75877dfe627abf20c2c179083aa3e2b34783dddf6d7c6aa005984eafb83e25',19:'ec26ef6e34236ea272e4be6f2155b304449364304ff7654aa48cf05ba2b7dd5d',20:'4e89827baacfe9bcd40513bb54feada41ec6f267d26d432d656fde3bfd5fa754',21:'8eb97615dbef3a96e7d52c640f19aa9b70a45a649215369e7a13544eea5a2fb8'}

def scan(order,targets):
    rows=[(list(2*k+1 for k in range(1,int(mask).bit_length()+1) if int(mask)>>(k-1)&1),s,mask) for mask,s,n,anchors in targets]
    smin=min(b[1] for b in rows);n=order;stats=Counter()
    with urlopen(URL.format(n),timeout=150) as f: data=f.read()
    digest=sha256(data).hexdigest()
    if n in CHECKSUMS:assert digest==CHECKSUMS[n]
    with ZipFile(BytesIO(data)) as za:
        with za.open(next(z.filename for z in za.infolist() if z.filename.lower().endswith('.bkp'))) as f:
            for idx,line in enumerate(f):
                if not line.strip():continue
                count,ws,hs,rest=line.split(None,3);w,h=map(int,(ws,hs));assert int(count)==n
                stats['graphs']+=1
                if smin**2*(w-h)**2>n*w*h:continue
                stats['aspect']+=1
                codes=rest.split(b'*')[0].strip();a=sorted(map(int,re.findall(rb'\d+',codes)))
                assert len(a)==n and sum(i*i for i in a)==w*h
                for labels,s,mask in rows:
                    if s*s*(w-h)**2>n*w*h:continue
                    maxdot=sum(x*y for x,y in zip(a,labels));loss=maxdot-s*(w+h)
                    if loss<0 or loss%2:continue
                    stats['majorization']+=1
                    # Any attainable orientation has this subset sum of source lengths.
                    subset2=sum(a)+s*(h-w)
                    if subset2<0 or subset2%2:continue
                    goal=subset2//2;bits=1
                    for x in a:bits|=bits<<x
                    if not (bits>>goal)&1:continue
                    stats['sign']+=1
                    print('SURVIVOR',json.dumps([n,idx,w,h,mask,s,loss,codes.decode()]),flush=True)
    print('SCAN',json.dumps([n,digest,stats]),flush=True)

if __name__=='__main__':
    with open(sys.argv[1]) as src:targets=json.load(src)['target_inventories']
    for order,group in sorted(targets.items()):scan(int(order),group)
