"""Verify a lossless partition of all continuation certificates into groups of four."""
from hashlib import sha256
import json, re, sys
from pathlib import Path

def read_varint(bits, fuel):
    value = 0
    for index in range(fuel):
        digit = bits % 64
        bits >>= 6
        value += (digit % 32) << (5*index)
        if digit < 32:
            return value, bits, 6*(index+1)
    raise ValueError("unterminated variable integer")

def split(source):
    pages = re.findall(r"^def rows(\d+) := decode (\d+) 0 (0x[0-9a-f]+)$", source, re.M)
    assert len(pages) == 121
    groups = []
    for page_number, row_count, encoded in pages:
        row_count = int(row_count)
        bits = int(encoded, 16)
        prior = consumed = recovered = 0
        for start in range(0,row_count,4):
            old_prior = prior
            old_bits = bits
            beginning = consumed
            masks = []
            for row_index in range(start, min(row_count,start+4)):
                delta, tail, word_width = read_varint(bits,10)
                length, body, size_width = read_varint(tail,4)
                prior += delta
                assert prior.bit_count() == 23 and prior < 2**45
                masks.append(prior)
                consumed += word_width + size_width + length
                bits = body >> length
            width = consumed - beginning
            payload = old_bits % (1 << width)
            assert old_bits == ((bits << width) | payload)
            recovered |= payload << beginning
            groups.append(dict(page=int(page_number),start=start,stop=row_index+1,
                               prior=old_prior,width=width,payload=hex(payload),masks=masks))
        assert bits==0 and recovered==int(encoded,16)
    masks = [w for g in groups for w in g["masks"]]
    assert len(groups)==723 and len(masks)==len(set(masks))==2892 and sorted(masks)==masks
    digest = sha256("\n".join(map(str,masks)).encode()).hexdigest()
    assert digest == "98a962ce1b33f4b090a90c7ffbb529ebf636a212a634e1a90e46de181ccc4fb3"
    return groups, digest

if __name__=="__main__":
    source = Path(sys.argv[1]).read_bytes()
    groups, digest = split(source.decode())
    print(json.dumps({"candidate_sha256":sha256(source).hexdigest(),"pages":121,"groups":len(groups),
                      "rows":2892,"group_width":4,"sorted_masks_sha256":digest},indent=2))
