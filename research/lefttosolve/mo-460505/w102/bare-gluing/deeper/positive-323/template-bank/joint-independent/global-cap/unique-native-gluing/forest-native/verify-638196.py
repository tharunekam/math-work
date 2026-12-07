import base64, hashlib, json, urllib.request, zlib

REPOSITORY = "https://raw.githubusercontent.com/tharunekam/math-work"
PREVIOUS = "ebefc03af5cf1313d4f38a814eb6c0b80582acfc"
PREVIOUS_PATH = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638190.json"
CERTIFICATE = "8d0665d61c37b5f17d5b500e48b802ab55b926c3"
CERTIFICATE_PATH = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/chunks/000-012.json"
EXPECTED_SOURCE = "2aaa9ad4d98fee222f6250fb2b511d83cf2ce206d494dc3f223b0121503cebd8"

def load_at(commit,path):
    with urllib.request.urlopen(f"{REPOSITORY}/{commit}/{path}",timeout=40) as f:
        return json.load(f)

def digits(x):
    return tuple(x//3**k%3 for k in range(7))

def enc(x):
    return sum(a*3**k for k,a in enumerate(x))

def axis(x):
    return min(enc(x),enc(tuple(-a%3 for a in x)))

def census(base,packet):
    raw=bytearray(zlib.decompress(base64.b64decode(base["bitmask_zlib_base64"])))
    assert hashlib.sha256(raw).hexdigest()==EXPECTED_SOURCE
    assert sum(x.bit_count() for x in raw)==638190
    results=[r for r in packet["rows"] if "translated_planes" in r]
    assert [r["assumption"] for r in results]==[[41,103],[41,147]]
    assert [len(r["steps"]) for r in results]==[3,2]
    cells=[]
    for row in results:
        d,t=row["assumption"]; a,b=digits(d),digits(t)
        axes=sorted({axis(a),axis(tuple((x+y)%3 for x,y in zip(a,b))),axis(tuple((x-y)%3 for x,y in zip(a,b)))})
        assert len(axes)==3
        for i in axes:
            offset=2187*i+t; byte,bit=divmod(offset,8)
            assert not raw[byte]&(1<<bit)
            raw[byte]|=1<<bit; cells.append([i,t])
    count=sum(x.bit_count() for x in raw); hash_=hashlib.sha256(raw).hexdigest()
    assert count==638196 and hash_=="8c72c8f858943f6198a8ffa2c497490b81ecef8fc74b65ede867740d388734d3"
    return {"cells":cells,"total":count,"sha256":hash_}

if __name__=="__main__":
    print(json.dumps(census(load_at(PREVIOUS,PREVIOUS_PATH),load_at(CERTIFICATE,CERTIFICATE_PATH))))
