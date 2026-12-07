export function decodeFourOblongs(archive, index) {
 const digits='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
 const bytes=[];let rest=0,nbits=0;
 for(const ch of archive.base64){const dig=digits.indexOf(ch);if(dig<0)continue;
  rest=(rest<<6)|dig;nbits+=6;if(nbits>=8){nbits-=8;bytes.push((rest>>>nbits)&255);}}
 if(bytes.length!==archive.bytes)throw Error('Byte length mismatch');
 let cursor=0;
 function uint(){let value=0,place=1;while(cursor<bytes.length){
  const b=bytes[cursor++];value+=place*(b&127);if(b<128)return value;place*=128;
 }throw Error('Truncated four-oblong recipe');}
 if(index.rules.length!==archive.ruleIndex.rules)throw Error('Rule index length mismatch');
 const known=new Set(),rows=[];
 while(cursor<bytes.length){
  const p=uint(),ids=[uint(),uint(),uint(),uint()],parts=[];let mask=0n;
  if(p<1||p+1>archive.domain.maximumParent)throw Error('Invalid parent');
  for(let i=0;i<4;i++){
   const parent=p+(i>=2?1:0),id=ids[i];let m;
   if(id===0){m=1n<<BigInt(parent-1);parts.push(null);}
   else {const row=index.rules[id-1];if(!row||row[0]!==parent)throw Error('Wrong rule parent');
    m=BigInt('0x'+row[1]);parts.push(row[1]);}
   if(m&mask)throw Error('A label occurs twice');mask|=m;
  }
  if(mask>>BigInt(archive.domain.rawCap))throw Error('Cap exceeded');
  const h=mask.toString(16);if(known.has(h))throw Error('Duplicate result');
  known.add(h);rows.push([h,2*(p+1),p,...parts]);
 }
 if(rows.length!==archive.count)throw Error('Output count mismatch');
 return rows;
}
