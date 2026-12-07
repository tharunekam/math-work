(() => {
function assert(ok, message) { if (!ok) throw Error(message); }
function base64(text) {
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const output = [];
  let bits = 0, value = 0;
  for (const ch of text.replace(/\s/g, "")) {
    if (ch === "=") break;
    const digit = alphabet.indexOf(ch);
    assert(digit >= 0, "Invalid base64");
    value = (value << 6) | digit;
    bits += 6;
    if (bits >= 8) { bits -= 8; output.push((value >>> bits) & 255); }
  }
  return Uint8Array.from(output);
}
function utf8(bytes) {
  const chars = [];
  for (let i = 0; i < bytes.length;) {
    const first = bytes[i++];
    if (first < 128) { chars.push(String.fromCharCode(first)); continue; }
    const count = first < 224 ? 1 : first < 240 ? 2 : 3;
    let value = first & (count === 1 ? 31 : count === 2 ? 15 : 7);
    for (let j = 0; j < count; j++) {
      assert(i < bytes.length && (bytes[i] & 192) === 128, "Invalid UTF8");
      value = (value << 6) | (bytes[i++] & 63);
    }
    chars.push(String.fromCodePoint(value));
  }
  return chars.join("");
}
function sha256(input) {
  const constants = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
  ];
  const state = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const length = Math.ceil((input.length + 9) / 64) * 64;
  const bytes = new Uint8Array(length); bytes.set(input); bytes[input.length] = 128;
  const bitLength = BigInt(input.length) * 8n;
  for (let i = 0; i < 8; i++) bytes[length - 1 - i] = Number((bitLength >> BigInt(8*i)) & 255n);
  const words = new Uint32Array(64), rotate = (x,n) => (x >>> n) | (x << (32-n));
  for (let offset = 0; offset < length; offset += 64) {
    for (let i = 0; i < 16; i++) {
      const p = offset + 4*i;
      words[i] = ((bytes[p]<<24)|(bytes[p+1]<<16)|(bytes[p+2]<<8)|bytes[p+3]) >>> 0;
    }
    for (let i = 16; i < 64; i++) {
      const a = words[i-15], b = words[i-2];
      const s0 = rotate(a,7)^rotate(a,18)^(a>>>3), s1 = rotate(b,17)^rotate(b,19)^(b>>>10);
      words[i] = (words[i-16] + s0 + words[i-7] + s1) >>> 0;
    }
    let [a,b,c,d,e,f,g,h] = state;
    for (let i = 0; i < 64; i++) {
      const s1 = rotate(e,6)^rotate(e,11)^rotate(e,25);
      const choose = (e&f)^(~e&g);
      const t1 = (h+s1+choose+constants[i]+words[i])>>>0;
      const s0 = rotate(a,2)^rotate(a,13)^rotate(a,22);
      const majority = (a&b)^(a&c)^(b&c);
      const t2 = (s0+majority)>>>0;
      h=g; g=f; f=e; e=(d+t1)>>>0; d=c; c=b; b=a; a=(t1+t2)>>>0;
    }
    for (const [i,value] of [a,b,c,d,e,f,g,h].entries()) state[i]=(state[i]+value)>>>0;
  }
  return state.map(v=>v.toString(16).padStart(8,"0")).join("");
}
function crc32(bytes) {
  let crc = 0xffffffff;
  for (const byte of bytes) {
    crc ^= byte;
    for (let bit=0; bit<8; bit++) crc=(crc>>>1)^((crc&1)?0xedb88320:0);
  }
  return (crc^0xffffffff)>>>0;
}
function gunzip(input) {
  assert(input[0]===31 && input[1]===139 && input[2]===8,"Gzip header");
  const flags=input[3]; assert((flags&224)===0,"Reserved gzip flags");
  const little=(p)=>(input[p]|(input[p+1]<<8)|(input[p+2]<<16)|(input[p+3]<<24))>>>0;
  let position=10;
  if(flags&4) { const n=input[position]|(input[position+1]<<8); position+=2+n; }
  if(flags&8) { while(input[position++]!==0) assert(position<input.length,"Gzip filename"); }
  if(flags&16) { while(input[position++]!==0) assert(position<input.length,"Gzip comment"); }
  if(flags&2) position+=2;
  const size=little(input.length-4); assert(size<=67108864,"Archive too large for this reader");
  const output=new Uint8Array(size); let used=0,cache=0,available=0;
  function bits(count) {
    while(available<count) {
      assert(position<input.length-8,"Deflate input ended");
      cache|=input[position++]<<available; available+=8;
    }
    const result=cache&((1<<count)-1); cache>>>=count; available-=count;
    return result;
  }
  function table(lengths) {
    const counts=new Uint16Array(16), next=new Uint16Array(16), map=new Map();
    let maximum=0, code=0;
    for(const n of lengths) { assert(n<=15,"Huffman length"); if(n) counts[n]++; maximum=Math.max(maximum,n); }
    for(let n=1;n<=15;n++) { code=(code+counts[n-1])<<1; next[n]=code; assert(code+counts[n]<=2**n,"Oversubscribed Huffman code"); }
    for(let symbol=0;symbol<lengths.length;symbol++) {
      const n=lengths[symbol]; if(!n)continue;
      let word=next[n]++,reverse=0;
      for(let i=0;i<n;i++) { reverse=(reverse<<1)|(word&1);word>>>=1; }
      map.set(n*65536+reverse,symbol);
    }
    return {map,maximum};
  }
  function symbol(tree) {
    let word=0;
    for(let n=1;n<=tree.maximum;n++) {
      word|=bits(1)<<(n-1);
      const key=n*65536+word;
      if(tree.map.has(key)) return tree.map.get(key);
    }
    throw Error("Invalid Huffman symbol");
  }
  function emit(value) { assert(used<output.length,"Deflate output overflow");output[used++]=value; }
  const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distanceBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distanceExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=false;
  while(!final) {
    final=bits(1)===1; const type=bits(2);
    if(type===0) {
      cache=0;available=0;const n=bits(16),inverse=bits(16);
      assert((n^inverse)===65535,"Stored block length");
      for(let i=0;i<n;i++)emit(bits(8));
      continue;
    }
    assert(type!==3,"Reserved deflate block");
    let literals,distances;
    if(type===1) {
      const lengths=Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8);
      literals=table(lengths);distances=table(new Array(32).fill(5));
    } else {
      const nl=bits(5)+257, nd=bits(5)+1, nc=bits(4)+4;
      const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15], lengths=new Array(19).fill(0);
      for(let i=0;i<nc;i++)lengths[order[i]]=bits(3);
      const codeTree=table(lengths), all=[];
      while(all.length<nl+nd) {
        const value=symbol(codeTree);
        if(value<16)all.push(value);
        else {
          let repeat,entry=0;
          if(value===16) { assert(all.length>0,"Missing repeated Huffman length");entry=all[all.length-1];repeat=3+bits(2); }
          else if(value===17)repeat=3+bits(3);
          else { assert(value===18,"Invalid Huffman repeat");repeat=11+bits(7); }
          assert(all.length+repeat<=nl+nd,"Huffman repetition overflow");
          for(let i=0;i<repeat;i++)all.push(entry);
        }
      }
      assert(all[256]>0,"Missing end-of-block symbol");
      literals=table(all.slice(0,nl));distances=table(all.slice(nl));
    }
    while(true) {
      const value=symbol(literals);
      if(value<256) { emit(value);continue; }
      if(value===256)break;
      assert(value<=285,"Reserved length symbol");
      const index=value-257, count=lengthBase[index]+bits(lengthExtra[index]);
      const d=symbol(distances);assert(d<30,"Reserved distance symbol");
      const distance=distanceBase[d]+bits(distanceExtra[d]);
      assert(distance<=used,"Distance precedes output");
      for(let i=0;i<count;i++)emit(output[used-distance]);
    }
  }
  assert(used===size,"Gzip ISIZE mismatch");
  assert(crc32(output)===little(input.length-8),"Gzip CRC32 mismatch");
  return output;
}
function untar(bytes) {
  const files={};let position=0;
  function field(start,length) {
    let end=start;while(end<start+length && bytes[end]!==0)end++;
    return utf8(bytes.slice(start,end));
  }
  while(position+512<=bytes.length && bytes[position]!==0) {
    const name=field(position,100), prefix=field(position+345,155), size=parseInt(field(position+124,12).trim(),8);
    const expected=parseInt(field(position+148,8).trim(),8);let checksum=0;
    for(let i=0;i<512;i++)checksum+=i>=148&&i<156?32:bytes[position+i];
    assert(checksum===expected,"Tar header checksum mismatch");
    assert(Number.isSafeInteger(size)&&size>=0,"Tar size");
    assert(bytes[position+156]===0||bytes[position+156]===48,"Unsupported tar member");
    const path=prefix?prefix+"/"+name:name;
    assert(!(path in files),"Duplicate archive path");
    assert(position+512+size<=bytes.length,"Tar member outside archive");
    files[path]=bytes.slice(position+512,position+512+size);
    position+=512+Math.ceil(size/512)*512;
  }
  for(let i=position;i<bytes.length;i++)assert(bytes[i]===0,"Nonzero tar trailer");
  return files;
}
return {base64,utf8,sha256,crc32,gunzip,untar};
})()
