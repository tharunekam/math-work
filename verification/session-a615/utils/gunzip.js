// Capsule recovery without a filesystem or Node-specific APIs.
// Checks the gzip CRC32 and uncompressed size; capsule SHA-256 remains the authenticity check.
export function gunzipB64(s) {
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 let acc=0,bits=0,input=[];
 for(const c of s){if(c==="=")break;const v=alphabet.indexOf(c);if(v<0)continue;acc=(acc<<6)|v;bits+=6;if(bits>=8){bits-=8;input.push((acc>>>bits)&255);}}
 if(input[0]!==31||input[1]!==139||input[2]!==8)throw Error("gzip header");
 let off=10,flags=input[3];if(flags&4){const n=input[off]+256*input[off+1];off+=n+2;}for(const f of [8,16])if(flags&f){while(input[off++]!==0){}}if(flags&2)off+=2;
 let pos=off*8;const out=[];
 function rb(n){let v=0;for(let j=0;j<n;j++,pos++)v|=((input[pos>>3]>>(pos&7))&1)<<j;return v;}
 function ht(lengths){const counts=Array(16).fill(0),next=Array(16).fill(0),map=new Map();for(const l of lengths)counts[l]++;let c=0;for(let b=1;b<16;b++){c=(c+(counts[b-1]||0))<<1;if(b===1)c=0;next[b]=c;}for(let sym=0;sym<lengths.length;sym++){const l=lengths[sym];if(!l)continue;let x=next[l]++,rev=0;for(let i=0;i<l;i++){rev=(rev<<1)|(x&1);x>>=1;}map.set((l<<16)|rev,sym);}return map;}
 function dec(t){let c=0;for(let l=1;l<=15;l++){c|=rb(1)<<(l-1);const k=(l<<16)|c;if(t.has(k))return t.get(k);}throw Error("invalid code "+pos);}
 const LB=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258], LE=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const DB=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577], DE=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final;
 do{
  final=rb(1);const type=rb(2);
  if(type===0){pos=(pos+7)&~7;const n=rb(16),nn=rb(16);if((n^nn)!==65535)throw Error("stored block");for(let i=0;i<n;i++)out.push(rb(8));continue;}
  let lit,dist;
  if(type===1){lit=ht(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=ht(Array(32).fill(5));}
  else if(type===2){const nl=rb(5)+257,nd=rb(5)+1,nc=rb(4)+4;const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=rb(3);const ch=ht(cl),lens=[];while(lens.length<nl+nd){const z=dec(ch);if(z<=15)lens.push(z);else{const n=z===16?rb(2)+3:z===17?rb(3)+3:rb(7)+11,v=z===16?lens[lens.length-1]:0;for(let j=0;j<n;j++)lens.push(v);}}lit=ht(lens.slice(0,nl));dist=ht(lens.slice(nl));}
  else throw Error("reserved block");
  for(;;){const v=dec(lit);if(v<256)out.push(v);else if(v===256)break;else{const k=v-257,len=LB[k]+rb(LE[k]),d=dec(dist),distance=DB[d]+rb(DE[d]);if(distance>out.length)throw Error("bad distance");for(let j=0;j<len;j++)out.push(out[out.length-distance]);}}
 }while(!final);
 let crc=0xffffffff;for(const b of out){crc^=b;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;const p=input.length-8,expected=(input[p]|(input[p+1]<<8)|(input[p+2]<<16)|(input[p+3]<<24))>>>0,size=(input[p+4]|(input[p+5]<<8)|(input[p+6]<<16)|(input[p+7]<<24))>>>0;
 if(crc!==expected||size!==out.length)throw Error("gzip checksum mismatch");
 let result="";for(let i=0;i<out.length;i++){let n=out[i];if(n>=240){n=((n&7)<<18)|((out[++i]&63)<<12)|((out[++i]&63)<<6)|(out[++i]&63);}else if(n>=224){n=((n&15)<<12)|((out[++i]&63)<<6)|(out[++i]&63);}else if(n>=192){n=((n&31)<<6)|(out[++i]&63);}result+=String.fromCodePoint(n);}
 return result;
}
