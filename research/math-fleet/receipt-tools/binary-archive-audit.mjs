export function sha256(bytes){
 const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const padded=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);padded.set(bytes);padded[bytes.length]=128;
 const bits=BigInt(bytes.length)*8n;for(let i=0;i<8;i++)padded[padded.length-1-i]=Number(bits>>BigInt(8*i)&255n);
 let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const rot=(x,n)=>(x>>>n)|(x<<(32-n)),w=new Int32Array(64);
 for(let offset=0;offset<padded.length;offset+=64){
  for(let i=0;i<16;i++)w[i]=(padded[offset+4*i]<<24)|(padded[offset+4*i+1]<<16)|(padded[offset+4*i+2]<<8)|padded[offset+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2],x=rot(a,7)^rot(a,18)^(a>>>3),y=rot(b,17)^rot(b,19)^(b>>>10);w[i]=(w[i-16]+x+w[i-7]+y)|0;}
  let[a,b,c,d,e,f,g,j]=h;
  for(let i=0;i<64;i++){
   const sum1=rot(e,6)^rot(e,11)^rot(e,25),choose=(e&f)^(~e&g),t1=(j+sum1+choose+k[i]+w[i])|0;
   const sum0=rot(a,2)^rot(a,13)^rot(a,22),majority=(a&b)^(a&c)^(b&c),t2=(sum0+majority)|0;
   j=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;
  }
  h=h.map((v,i)=>(v+[a,b,c,d,e,f,g,j][i])|0);
 }
 return h.map(v=>(v>>>0).toString(16).padStart(8,"0")).join("");
}

export function sha1(bytes){
 const padded=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);padded.set(bytes);padded[bytes.length]=128;
 const bits=BigInt(bytes.length)*8n;for(let i=0;i<8;i++)padded[padded.length-1-i]=Number((bits>>BigInt(8*i))&255n);
 let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
 const rotate=(x,n)=>(x<<n)|(x>>>(32-n)),words=new Int32Array(80);
 for(let offset=0;offset<padded.length;offset+=64){
  for(let i=0;i<16;i++)words[i]=(padded[offset+4*i]<<24)|(padded[offset+4*i+1]<<16)|(padded[offset+4*i+2]<<8)|padded[offset+4*i+3];
  for(let i=16;i<80;i++)words[i]=rotate(words[i-3]^words[i-8]^words[i-14]^words[i-16],1);
  let[a,b,c,d,e]=h;
  for(let i=0;i<80;i++){
   let f,k;
   if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}
   else if(i<40){f=b^c^d;k=0x6ed9eba1;}
   else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
   else {f=b^c^d;k=0xca62c1d6;}
   const next=(rotate(a,5)+f+e+k+words[i])|0;
   e=d;d=c;c=rotate(b,30);b=a;a=next;
  }
  h=h.map((x,i)=>(x+[a,b,c,d,e][i])|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

export function gitBlob(bytes){
 const prefix=Uint8Array.from("blob "+bytes.length+"\0",c=>c.charCodeAt(0));
 const combined=new Uint8Array(prefix.length+bytes.length);combined.set(prefix);combined.set(bytes,prefix.length);
 return sha1(combined);
}

export function verifyZip(bytes){
 function need(ok,message){if(!ok)throw Error(message);}
 const u16=i=>bytes[i]|bytes[i+1]<<8;
 const u32=i=>(bytes[i]|bytes[i+1]<<8|bytes[i+2]<<16|bytes[i+3]<<24)>>>0;
 function utf8(buffer){return decodeURIComponent(Array.from(buffer,x=>"%"+x.toString(16).padStart(2,"0")).join(""));}
 let end=-1;
 for(let i=bytes.length-22;i>=Math.max(0,bytes.length-65557);i--){
  if(u32(i)===0x06054b50&&i+22+u16(i+20)===bytes.length){end=i;break;}
 }
 need(end>=0,"missing ZIP directory");
 need(u16(end+4)===0&&u16(end+6)===0&&u16(end+8)===u16(end+10),"split ZIP");
 const entries=u16(end+10),directory=u32(end+16),directorySize=u32(end+12);
 need(directory+directorySize===end,"directory bounds");
 const crcTable=Array.from({length:256},(_,i)=>{let c=i;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);return c>>>0;});
 function crc32(data){let c=0xffffffff;for(const x of data)c=(c>>>8)^crcTable[(c^x)&255];return(c^0xffffffff)>>>0;}
 function inflate(input,size){
  let bit=0,written=0;
  const out=new Uint8Array(size);
  function read(n){need(bit+n<=input.length*8,"deflate input overrun");let result=0;for(let i=0;i<n;i++,bit++)result|=((input[bit>>3]>>(bit&7))&1)<<i;return result;}
  function tree(lengths){
   const count=Array(16).fill(0),next=Array(16).fill(0),tables=Array.from({length:16},()=>new Map());
   for(const length of lengths){need(length>=0&&length<=15,"Huffman length");if(length)count[length]++;}
   let code=0;
   for(let length=1;length<=15;length++){code=(code+count[length-1])*2;need(code+count[length]<=(1<<length),"oversubscribed Huffman tree");next[length]=code;}
   lengths.forEach((length,symbol)=>{if(length)tables[length].set(next[length]++,symbol);});
   return tables;
  }
  function symbol(tables){let code=0;for(let length=1;length<=15;length++){code=code*2+read(1);const result=tables[length].get(code);if(result!==undefined)return result;}throw Error("invalid Huffman symbol");}
  const lenBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lenExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=0;
  while(!final){
   final=read(1);const kind=read(2);
   if(kind===0){bit=(bit+7)&~7;const length=read(16);need((length^read(16))===65535,"stored deflate length");need(written+length<=size,"stored output bounds");for(let i=0;i<length;i++)out[written++]=read(8);continue;}
   need(kind!==3,"reserved deflate block");
   let literals,distances;
   if(kind===1){literals=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));distances=tree(Array(32).fill(5));}
   else{
    const literalCount=257+read(5),distanceCount=1+read(5),metaCount=4+read(4);
    const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],meta=Array(19).fill(0);
    for(let i=0;i<metaCount;i++)meta[order[i]]=read(3);
    const decoder=tree(meta),all=[];
    while(all.length<literalCount+distanceCount){
     const value=symbol(decoder);if(value<16){all.push(value);continue;}
     let count,repeated;
     if(value===16){need(all.length>0,"repeat without previous code");count=3+read(2);repeated=all.at(-1);}
     else if(value===17){count=3+read(3);repeated=0;}
     else {count=11+read(7);repeated=0;}
     need(all.length+count<=literalCount+distanceCount,"repeat overrun");
     for(let j=0;j<count;j++)all.push(repeated);
    }
    need(all[256]>0,"missing deflate terminator");literals=tree(all.slice(0,literalCount));distances=tree(all.slice(literalCount));
   }
   for(;;){
    const value=symbol(literals);
    if(value===256)break;
    if(value<256){need(written<size,"literal output overrun");out[written++]=value;continue;}
    need(value>=257&&value<=285,"bad length symbol");const length=lenBase[value-257]+read(lenExtra[value-257]);
    const ds=symbol(distances);need(ds<30,"bad distance symbol");const distance=distBase[ds]+read(distExtra[ds]);
    need(distance<=written&&written+length<=size,"deflate backreference bounds");
    for(let j=0;j<length;j++){out[written]=out[written-distance];written++;}
   }
  }
  need(written===size&&Math.ceil(bit/8)===input.length,"deflate output length");
  return out;
 }
 let cursor=directory;const files=Object.create(null),ranges=[];
 for(let i=0;i<entries;i++){
  need(u32(cursor)===0x02014b50&&cursor+46<=end,"central header");
  const flags=u16(cursor+8),method=u16(cursor+10),crc=u32(cursor+16),compressed=u32(cursor+20),size=u32(cursor+24),nameLength=u16(cursor+28),extra=u16(cursor+30),comment=u16(cursor+32),local=u32(cursor+42);
  need(!(flags&1)&&u16(cursor+34)===0,"encrypted or split entry");
  const name=utf8(bytes.slice(cursor+46,cursor+46+nameLength));
  need(!Object.hasOwn(files,name)&&!name.startsWith("/")&&!name.includes("\\")&&!name.split("/").includes(".."),"invalid ZIP name");
  need(u32(local)===0x04034b50&&u16(local+6)===flags&&u16(local+8)===method,"local header");
  const localNameLength=u16(local+26),localExtra=u16(local+28);
  need(utf8(bytes.slice(local+30,local+30+localNameLength))===name,"local name");
  if(!(flags&8))need(u32(local+14)===crc&&u32(local+18)===compressed&&u32(local+22)===size,"local size or CRC");
  const start=local+30+localNameLength+localExtra,stop=start+compressed;
  need(stop<=directory&&start>=local,"compressed bounds");
  ranges.push([local,stop]);
  const data=bytes.slice(start,stop);
  let out;
  if(method===0){need(compressed===size,"stored length");out=data;}
  else {need(method===8,"unsupported ZIP method");out=inflate(data,size);}
  need(crc32(out)===crc,"CRC mismatch "+name);files[name]=out;
  cursor+=46+nameLength+extra+comment;
 }
 need(cursor===directory+directorySize,"directory end");
 ranges.sort((a,b)=>a[0]-b[0]);for(let i=1;i<ranges.length;i++)need(ranges[i-1][1]<=ranges[i][0],"overlapping ZIP entries");
 return files;
}

export function readManifest(bytes,expected){
 if(sha256(bytes)!==expected)throw Error("Original archive digest mismatch");
 const files=verifyZip(bytes);
 const decode=b=>decodeURIComponent(Array.from(b,x=>"%"+x.toString(16).padStart(2,"0")).join(""));
 const entries=Object.keys(files).filter(n=>!n.endsWith("/")),names=new Set();
 if(!Object.hasOwn(files,"SHA256SUMS"))throw Error("Missing manifest");
 for(const line of decode(files.SHA256SUMS).split(/\r?\n/).filter(Boolean)){
  const match=line.match(/^([0-9a-f]{64}) [ *](?:\.\/)?(.+)$/);
  if(!match||names.has(match[2])||match[2]==="SHA256SUMS"||!Object.hasOwn(files,match[2]))throw Error("Invalid manifest row");
  if(sha256(files[match[2]])!==match[1])throw Error("Manifest mismatch "+match[2]);
  names.add(match[2]);
 }
 if(names.size!==entries.length-1)throw Error("Incomplete manifest");
 return {files,entryCount:entries.length-1};
}
