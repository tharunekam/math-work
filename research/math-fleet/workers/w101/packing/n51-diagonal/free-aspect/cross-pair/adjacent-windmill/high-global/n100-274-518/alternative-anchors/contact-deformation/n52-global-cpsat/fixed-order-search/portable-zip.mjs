export const portableZipTools = ()=>{
 function fromBase64(text){
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const clean=text.replace(/\s/g,"");
  if(clean.length%4)throw Error("Invalid base64 length");
  const padding=clean.endsWith("==")?2:clean.endsWith("=")?1:0;
  const result=new Uint8Array(clean.length/4*3-padding);
  let offset=0;
  for(let i=0;i<clean.length;i+=4){
   const values=[0,1,2,3].map(j=>clean[i+j]==="="?0:alphabet.indexOf(clean[i+j]));
   if(values.some(v=>v<0))throw Error("Invalid base64 digit");
   const value=(values[0]<<18)|(values[1]<<12)|(values[2]<<6)|values[3];
   for(const shift of [16,8,0])if(offset<result.length)result[offset++]=(value>>>shift)&255;
  }
  return result;
 }
 function utf8(bytes){
  let result="";
  for(let i=0;i<bytes.length;){
   let code=bytes[i++],extra=0;
   if(code>=240){code&=7;extra=3;}
   else if(code>=224){code&=15;extra=2;}
   else if(code>=192){code&=31;extra=1;}
   else if(code>=128)throw Error("Invalid UTF8 leading byte");
   while(extra--){if(i>=bytes.length||(bytes[i]&192)!==128)throw Error("Invalid UTF8 continuation");code=(code<<6)|(bytes[i++]&63);}
   result+=String.fromCodePoint(code);
  }
  return result;
 }
 const crcTable=Array.from({length:256},(_,value)=>{
  for(let j=0;j<8;j++)value=(value>>>1)^((value&1)?0xedb88320:0);
  return value>>>0;
 });
 function crc32(bytes){let value=0xffffffff;for(const byte of bytes)value=(value>>>8)^crcTable[(value^byte)&255];return(value^0xffffffff)>>>0;}
 function inflate(bytes,size){
  let bit=0,position=0;
  const output=new Uint8Array(size);
  function read(count){let value=0;for(let j=0;j<count;j++,bit++){if(bit>=8*bytes.length)throw Error("Deflate truncated");value|=((bytes[bit>>>3]>>>(bit&7))&1)<<j;}return value;}
  function tree(lengths){
   const maximum=Math.max(...lengths),counts=new Array(maximum+1).fill(0),next=new Array(maximum+1).fill(0),maps=Array.from({length:maximum+1},()=>new Map());
   for(const length of lengths)if(length)counts[length]++;
   let code=0;
   for(let length=1;length<=maximum;length++){code=(code+(counts[length-1]||0))*2;next[length]=code;}
   lengths.forEach((length,symbol)=>{if(!length)return;let canonical=next[length]++,reversed=0;for(let j=0;j<length;j++)reversed=(reversed<<1)|((canonical>>>j)&1);maps[length].set(reversed,symbol);});
   return {maximum,maps};
  }
  function symbol(codes){let value=0;for(let length=1;length<=codes.maximum;length++){value|=read(1)<<(length-1);const found=codes.maps[length].get(value);if(found!==undefined)return found;}throw Error("Invalid Huffman code");}
  const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distanceBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distanceExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=false;
  while(!final){
   final=!!read(1);const type=read(2);
   if(type===0){
    bit=(bit+7)&~7;const count=read(16),complement=read(16);
    if((count^complement)!==65535)throw Error("Invalid stored block");
    for(let j=0;j<count;j++){if(position>=size)throw Error("Inflate overflow");output[position++]=read(8);}
    continue;
   }
   let literals,distances;
   if(type===1){
    literals=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));
    distances=tree(new Array(32).fill(5));
   }else if(type===2){
    const literalCount=read(5)+257,distanceCount=read(5)+1,codeCount=read(4)+4;
    const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],codeLengths=new Array(19).fill(0);
    for(let j=0;j<codeCount;j++)codeLengths[order[j]]=read(3);
    const codes=tree(codeLengths),lengths=[];
    while(lengths.length<literalCount+distanceCount){
     const value=symbol(codes);
     if(value<16)lengths.push(value);
     else{
      if(value===16&&!lengths.length)throw Error("Missing previous code length");
      const count=value===16?read(2)+3:value===17?read(3)+3:read(7)+11;
      const repeated=value===16?lengths[lengths.length-1]:0;
      for(let j=0;j<count;j++)lengths.push(repeated);
     }
    }
    if(lengths.length!==literalCount+distanceCount)throw Error("Code length overflow");
    literals=tree(lengths.slice(0,literalCount));distances=tree(lengths.slice(literalCount));
   }else throw Error("Reserved deflate block");
   for(;;){
    const value=symbol(literals);
    if(value===256)break;
    if(value<256){if(position>=size)throw Error("Inflate overflow");output[position++]=value;continue;}
    const index=value-257;if(index>=lengthBase.length)throw Error("Invalid length symbol");
    const count=lengthBase[index]+read(lengthExtra[index]),distanceSymbol=symbol(distances);
    if(distanceSymbol>=distanceBase.length)throw Error("Invalid distance symbol");
    const distance=distanceBase[distanceSymbol]+read(distanceExtra[distanceSymbol]);
    if(distance>position||position+count>size)throw Error("Invalid backreference");
    for(let j=0;j<count;j++){output[position]=output[position-distance];position++;}
   }
  }
  if(position!==size)throw Error("Unexpected decompressed size");
  return output;
 }
 function unzip(base64){
  const bytes=fromBase64(base64);
  const u16=i=>bytes[i]+256*bytes[i+1],u32=i=>(bytes[i]+256*bytes[i+1]+65536*bytes[i+2]+16777216*bytes[i+3])>>>0;
  let end=bytes.length-22;
  while(end>=Math.max(0,bytes.length-65557)&&u32(end)!==0x06054b50)end--;
  if(end<0||u32(end)!==0x06054b50)throw Error("ZIP directory absent");
  if(u16(end+4)||u16(end+6))throw Error("Multi-volume ZIP");
  const count=u16(end+10);let cursor=u32(end+16);
  const result=[];
  for(let i=0;i<count;i++){
   if(u32(cursor)!==0x02014b50)throw Error("Invalid ZIP directory");
   const flags=u16(cursor+8),method=u16(cursor+10),crc=u32(cursor+16),packed=u32(cursor+20),size=u32(cursor+24);
   const nameLength=u16(cursor+28),extraLength=u16(cursor+30),commentLength=u16(cursor+32),local=u32(cursor+42);
   const name=utf8(bytes.slice(cursor+46,cursor+46+nameLength));
   if(flags&1)throw Error("Encrypted ZIP");
   if(u32(local)!==0x04034b50)throw Error("Invalid local header");
   const start=local+30+u16(local+26)+u16(local+28),compressed=bytes.slice(start,start+packed);
   const content=method===0?compressed:method===8?inflate(compressed,size):null;
   if(!content||content.length!==size||crc32(content)!==crc)throw Error("ZIP entry integrity mismatch "+name);
   result.push({name,size,crc32:crc,bytes:content});
   cursor+=46+nameLength+extraLength+commentLength;
  }
  return result;
 }
 return {fromBase64,utf8,crc32,inflate,unzip};
};
