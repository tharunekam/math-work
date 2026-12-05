"use strict";
const rank=[2,32,2,9,7,15,0,14,10,22,2,20,5,15,19,3,7,25,10,7,7,15,25,3,10,20,2,20,11,15,23,13,0,32,10,9,7,15,0,12,10,22,2,20,15,15,21,13,7,25,10,5,7,15,25,3,10,18,2,20,13,15,23,13];
const good=new Set([28,57,78,103,115]);
const evolved=r=>r.slice(2).map((_,j)=>r[j]^(r[j+1]|r[j+2]));
for(let mask=0;mask<128;mask++){
  const a=Array.from({length:7},(_,i)=>(mask>>i)&1);
  const b=evolved(a),c=evolved(b),d=evolved(c);
  const bits=[a[1],b[1],c[1],d[0]],weights=[4,5,3,2];
  const charge=bits.reduce((s,bit,i)=>s+weights[i]*(5*(1-bit)-2),0);
  if(2*Number(!good.has(mask))+rank[mask&63]>charge+rank[mask>>1])throw Error("bad word "+mask);
}
const period=7,mask=(1<<period)-1;
const step=x=>(((x<<1)&mask)|(x>>(period-1)))^(x|((x>>1)|((x&1)<<(period-1))));
const rows=[27];while(rows.length<4)rows.push(step(rows[rows.length-1]));
const whites=rows.map(x=>{let w=0;for(let j=0;j<7;j++)w+=1-(x>>j&1);return w;});
let bad=0;for(let j=0;j<7;j++){let w=0;for(let k=0;k<7;k++)w|=(rows[0]>>((j+k)%7)&1)<<k;bad+=Number(!good.has(w));}
if(rows.join()!=="27,105,46,99"||whites.some(w=>w!==3)||bad!==7)throw Error("sharp witness");
console.log(JSON.stringify({words:128,rankMax:Math.max(...rank),rows,whites,bad,errors:0}));
