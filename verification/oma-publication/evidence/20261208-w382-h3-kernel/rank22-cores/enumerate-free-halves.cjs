function fastEnumerateHalf(span,rank,caps,visitMask,settings={}) {
 if(span>53)throw Error("unrepresentable board");const loN=Math.min(32,span),hiN=Math.max(0,span-32);
 const fullLow=loN===32?-1:(1<<loN)-1,fullHigh=(1<<hiN)-1;
 const prefixWidth = settings.prefixWidth ?? 0;
 const prefixBits = settings.prefixBits ?? 0;
 if(prefixWidth > 30 || prefixWidth > span || prefixBits < 0 || prefixBits >= 2**prefixWidth) throw Error("bad enumeration prefix");
 const powLo=Array.from({length:span},(_,i)=>i<32?1<<i:0),powHi=Array.from({length:span},(_,i)=>i>=32?1<<(i-32):0);
 const rules=Array.from({length:span},(_,i)=>{
   const list=[];for(let d=1;2*d<=i&&i+d<span;d++)list.push([powLo[i-d]|powLo[i-2*d],powHi[i-d]|powHi[i-2*d],powLo[i+d],powHi[i+d]]);
   return list;
 });
 const tileWidth=settings.tileWidth??15,mask=(1<<tileWidth)-1;
 const tile=new Uint8Array(1<<tileWidth);
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
 for(let x=1;x<tile.length;x++){let fallback=0;for(let d=1;3*d<tileWidth;d++){const z=x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d));if(z){let t=z&-z;fallback=Math.max(tile[x^t],tile[x^(t<<d)],tile[x^(t<<(2*d))],tile[x^(t<<(3*d))]);break;}}tile[x]=fallback||pop(x);}
 const pieces=[];for(const start of settings.offsets??[0,5,10]){const parts=[];let i=0;if(start>0){parts.push([0,(1<<start)-1]);i=start;}for(;i<span;i+=tileWidth)parts.push([i,mask]);pieces.push(parts);}
 function slice(lo,hi,i){if(i===0)return lo;if(i<32)return (lo>>>i)|(hi<<(32-i));return hi>>>(i-32);}
 function search(need,a,b,lo,hi) {
   states++;
   if((prefixBits & ~lo & ~a) !== 0) return;
   if(!need){if((lo & (2**prefixWidth-1)) !== prefixBits) return;visitMask((lo>>>0)+(hi>>>0)*2**32);count++;return;}
   if(!(a||b))return;
   const i=a?31-Math.clz32(a&-a):63-Math.clz32(b&-b);
   if(caps[span-i]<need||pop(a)+pop(b)<need)return;
   for(const group of pieces){let bound=0;for(const [j,m] of group)bound+=tile[slice(a,b,j)&m];if(bound<need)return;}
   a&=~powLo[i];b&=~powHi[i];
   if(i >= prefixWidth || !(prefixBits & powLo[i])) search(need,a,b,lo,hi);
   if(i < prefixWidth && !(prefixBits & powLo[i])) return;
   for(const [l,h,bl,bh] of rules[i])if((lo&l)===l&&(hi&h)===h){a&=~bl;b&=~bh;}
   search(need-1,a,b,lo|powLo[i],hi|powHi[i]);
 }
 let states=0,count=0;search(rank,fullLow,fullHigh,0,0);return{span,rank,states,count,tile_width:tileWidth,offsets:settings.offsets??[0,5,10]};
}


module.exports = {fastEnumerateHalf};
