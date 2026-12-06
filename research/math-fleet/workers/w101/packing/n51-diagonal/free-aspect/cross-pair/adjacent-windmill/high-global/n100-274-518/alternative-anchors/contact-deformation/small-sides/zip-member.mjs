/** Read one named member from a classic ZIP archive supplied as bytes. */
export function zipMember(bytes, filename, inflate){
 const u=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),n=bytes.length;
 const s16=i=>u.getUint16(i,true),s32=i=>u.getUint32(i,true);
 let end=n-22;
 for(;end>=Math.max(0,n-65557);end--)if(s32(end)===0x06054b50&&end+22+s16(end+20)===n)break;
 if(end<Math.max(0,n-65557)||s16(end+4)||s16(end+6))throw Error('invalid or multi-disk ZIP');
 let at=s32(end+16);const count=s16(end+10);
 for(let i=0;i<count;i++){
  if(s32(at)!==0x02014b50)throw Error('invalid ZIP directory');
  const flags=s16(at+8),codec=s16(at+10),size=s32(at+20),expected=s32(at+24),len=s16(at+28),off=s32(at+42);
  const name=String.fromCharCode(...bytes.subarray(at+46,at+46+len));
  if(name===filename){
   if((flags&1)||s32(off)!==0x04034b50)throw Error('unsupported entry');
   const start=off+30+s16(off+26)+s16(off+28);
   if(start+size>n)throw Error('short member');
   const data=bytes.subarray(start,start+size);
   const out=codec===0?data:codec===8?inflate(data):null;
   if(!out||out.length!==expected)throw Error('ZIP member size or compression mismatch');
   return out;
  }
  at+=46+len+s16(at+30)+s16(at+32);
 }
 throw Error('missing ZIP member '+filename);
}
