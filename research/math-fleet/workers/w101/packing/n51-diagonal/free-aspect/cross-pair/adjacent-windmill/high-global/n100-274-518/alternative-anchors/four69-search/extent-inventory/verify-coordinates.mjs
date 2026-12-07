export function encodeBoard(tiles){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",b=[];
 for(const [k,x,y,w,h] of tiles){
   if(![k,x,y,w,h].every(Number.isInteger)||k<1||k>127||x<0||x>511||y<0||y>511||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("board requires integer oblong coordinates");
   b.push(k+(w===k?128:0),x&255,y&255,(x>>8)+2*(y>>8));
 }
 let out="";for(let i=0;i<b.length;i+=3){
  const z=(b[i]<<16)|((b[i+1]??0)<<8)|(b[i+2]??0);out+=alphabet[z>>18]+alphabet[(z>>>12)&63]+(i+1<b.length?alphabet[(z>>>6)&63]:"=")+(i+2<b.length?alphabet[z&63]:"=");
 }
 return out;
}
export function decodeBoard(input){
 const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",bytes=[];
 for(let i=0;i<input.length;i+=4){
  const z=(a.indexOf(input[i])<<18)|(a.indexOf(input[i+1])<<12)|((a.indexOf(input[i+2])&63)<<6)|(a.indexOf(input[i+3])&63);
  bytes.push((z>>>16)&255);if(input[i+2]!=="=")bytes.push((z>>>8)&255);if(input[i+3]!=="=")bytes.push(z&255);
 }
 if(bytes.length%4)throw Error("truncated board");const rows=[];for(let i=0;i<bytes.length;i+=4){
 const k=bytes[i]&127,x=bytes[i+1]+256*(bytes[i+3]&1),y=bytes[i+2]+128*(bytes[i+3]&2),upright=!!(bytes[i]&128);
 rows.push([k,x,y,k+(upright?0:1),k+(upright?1:0)]);}
 return rows;
}
export function checkBoard(tiles,width,height){
 const labels=new Set(),cells=new Uint8Array(width*height);let occupied=0;
 for(const[k,x,y,w,h]of tiles){if(labels.has(k)||![k,x,y,w,h].every(Number.isInteger)||k<=0||Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>width||y+h>height)throw Error("bad oblong");
 labels.add(k);for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++){if(cells[width*j+i]++)throw Error("overlap");occupied++;}}
 return{width,height,count:tiles.length,occupied,unused:cells.length-occupied,labels:[...labels].sort((a,b)=>a-b)};
}