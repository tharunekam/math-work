"""Read SHA-1-verified public Git tree objects without storing a pack on disk."""
import hashlib
import re
import struct
import urllib.request
import zlib


def packet(payload):
    return f'{len(payload)+4:04x}'.encode() + payload


def apply_delta(base, instructions):
    pos = 0

    def scalar():
        nonlocal pos
        result = shift = 0
        while True:
            byte = instructions[pos]
            pos += 1
            result |= (byte & 127) << shift
            if not byte & 128:
                return result
            shift += 7
            if shift > 63:
                raise ValueError('Oversized Git delta integer')

    if scalar() != len(base):
        raise ValueError('Incorrect Git delta base size')
    size = scalar()
    if size > 30_000_000:
        raise ValueError('Unexpectedly large Git tree')
    result = bytearray()
    while pos < len(instructions):
        op = instructions[pos]
        pos += 1
        if op & 128:
            offset = length = 0
            for bit in range(7):
                if op & (1 << bit):
                    value = instructions[pos]
                    pos += 1
                    if bit < 4:
                        offset |= value << (8 * bit)
                    else:
                        length |= value << (8 * (bit-4))
            length = length or 65536
            if offset+length>len(base):
                raise ValueError('Git delta extends beyond base')
            result.extend(base[offset:offset+length])
        elif op and pos+op <= len(instructions):
            result.extend(instructions[pos:pos+op]); pos += op
        else:
            raise ValueError('Invalid literal Git delta')
        if len(result) > size:
            raise ValueError('Git delta output overflow')
    if len(result) != size:
        raise ValueError('Git delta output size mismatch')
    return bytes(result)


def trees_from_pack(pack, wanted):
    if pack[:4]!=b'PACK' or hashlib.sha1(pack[:-20]).digest()!=pack[-20:]:
        raise ValueError('Git pack header or trailer invalid')
    version,count=struct.unpack('>II',pack[4:12])
    if version not in (2,3) or not 1<=count<=2*len(wanted)+2:
        raise ValueError('Unexpected Git pack version or object count')
    pos=12;end=len(pack)-20; objects={}; by_offset={}
    for _ in range(count):
        position=pos;c=pack[pos];pos+=1;kind=(c>>4)&7;size=c&15;shift=4
        while c&128:
            c=pack[pos];pos+=1;size|=(c&127)<<shift;shift+=7
        if size>30_000_000:
            raise ValueError('Unexpectedly large packed Git object')
        dependency=None
        if kind==6:
            c=pack[pos];pos+=1; distance=c&127
            while c&128:
                c=pack[pos];pos+=1;distance=((distance+1)<<7)+(c&127)
            dependency=by_offset.get(position-distance)
        elif kind==7:
            dependency=pack[pos:pos+20].hex();pos+=20
        elif kind!=2:
            raise ValueError(f'Expected only tree objects, received type {kind}')
        reader=zlib.decompressobj(); remaining=memoryview(pack)[pos:end]
        raw=reader.decompress(remaining,size+1)
        if len(raw)!=size or not reader.eof or reader.unconsumed_tail:
            raise ValueError('Invalid pack compression or inflated size')
        pos+=len(remaining)-len(reader.unused_data)
        if kind in (6,7):
            if dependency not in objects:
                raise ValueError('Git pack is thin or uses a forward reference')
            raw=apply_delta(objects[dependency],raw)
        sha=hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        if sha in objects:
            raise ValueError('Duplicate object in Git pack')
        objects[sha]=raw;by_offset[position]=sha
    if pos!=end or set(objects)!=set(wanted):
        raise ValueError('Git pack does not exactly satisfy requested tree set')
    return objects


def fetch_trees(ids,repo='lefttosolve2/open-math-agents'):
    if repo not in {'lefttosolve2/open-math-agents','tharunekam/open-math-agents'}:
        raise ValueError('Unexpected repository')
    wanted=list(dict.fromkeys(ids))
    if not 1<=len(wanted)<=40 or not all(re.fullmatch('[0-9a-f]{40}',x) for x in wanted):
        raise ValueError('Invalid immutable subtree request')
    data=packet(b'command=fetch\n')+b'0001'+b''.join(packet(x+b'\n') for x in [b'no-progress',b'ofs-delta',b'filter tree:0',b'deepen 1',*[b'want '+x.encode() for x in wanted],b'done'])+b'0000'
    req=urllib.request.Request('https://github.com/'+repo+'.git/git-upload-pack',data=data,headers={'Content-Type':'application/x-git-upload-pack-request','Accept':'application/x-git-upload-pack-result','Git-Protocol':'version=2','User-Agent':'git/2.43.0'})
    pack=bytearray();pack_section=False
    with urllib.request.urlopen(req,timeout=90) as response:
        if response.status!=200 or response.headers.get_content_type()!='application/x-git-upload-pack-result':
            raise ValueError('Git HTTP status or content type mismatch')
        while header:=response.read(4):
            length=int(header,16)
            if length<=2:
                continue
            if length<4:
                raise ValueError('Invalid Git packet length')
            pkt=response.read(length-4)
            if len(pkt)!=length-4:
                raise ValueError('Truncated Git packet')
            if not pack_section:
                if pkt==b'packfile\n':pack_section=True
                elif pkt.startswith(b'ERR '):raise ValueError(repr(pkt[:200]))
            elif pkt[:1]==b'\x01':
                pack.extend(pkt[1:])
                if len(pack)>90_000_000:raise ValueError('Git pack exceeded batch budget')
            elif pkt[:1]!=b'\x02':
                raise ValueError('Git stream error '+repr(pkt[:160]))
    return trees_from_pack(pack,wanted)
