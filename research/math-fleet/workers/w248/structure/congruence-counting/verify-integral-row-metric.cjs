'use strict';
function reconstruct(radius=21) {
 const canon=a=>a.find(x=>x)<0?a.map(x=>-x):a;
 const rowkey=(a,b)=>canon([a,b]).join();
 const id=a=>canon(a).join();
 const parity=([a,b,c,d])=>{
   const image=[[a,b],[c,d],[a+c,b+d]].map(([x,y])=>2*(x&1)+(y&1));
   const original=[2,1,3];let inversions=0;
   for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)inversions+=original.indexOf(image[i])>original.indexOf(image[j]);
   return inversions%2;
 };
 function bezout(a,b){
   if(!b)return [Math.abs(a),Math.sign(a),0];
   const q=Math.trunc(a/b),[g,x,y]=bezout(b,a-q*b);
   return [g,y,x-q*y];
 }
 const rows=[[0,1]],depth=new Map([['0,1',0]]);
 let frontier=rows.slice(),height=1;
 for(let d=1;d<=radius+1;d++){
   const next=[];
   for(const [a,b]of frontier)for(const pair of [[b,-a],[a,b+a],[a,b-a]]){
     const w=canon(pair),k=w.join();if(depth.has(k))continue;
     depth.set(k,d);rows.push(w);next.push(w);height=Math.max(height,...w.map(Math.abs));
   }frontier=next;
 }
 let genuine=new Map([['1,0,0,1',0]]),layer=[[1,0,0,1]];
 for(let d=1;d<=radius;d++){
   const next=[];
   for(const [a,b,c,e]of layer)for(const m of [[b,-a,e,-c],[a,a+b,c,c+e],[a,b-a,c,e-c]]){
     const k=id(m);if(genuine.has(k))continue;genuine.set(k,d);next.push(m);
   }layer=next;
 }
 const histogram=Array(radius+1).fill(0),rounding=[0,0];let tested=0;
 for(const [c,d] of rows){
   const bot=depth.get(rowkey(c,d));if(bot>radius)continue;
   const [g,x,y]=bezout(c,d);if(g!==1)throw Error('primitive row');
   const a0=y,b0=-x,first=Math.abs(c)>=Math.abs(d),step=first?c:d,base=first?a0:b0;
   const l=Math.ceil((-height-base*Math.sign(step))/Math.abs(step));
   const h=Math.floor((height-base*Math.sign(step))/Math.abs(step));
   for(let k=l;k<=h;k++){
     const a=a0+k*c,b=b0+k*d;if(Math.max(Math.abs(a),Math.abs(b))>height)continue;
     const top=depth.get(rowkey(a,b));if(top===undefined)continue;
     const m=[a,b,c,d],low=Math.max(bot,top-1),correct=(parity(m)-(low%2)+2)%2,r=low+correct;
     if(r>radius)continue;tested++;rounding[correct]++;histogram[r]++;
     const key=id(m);if(genuine.get(key)!==r)throw Error('word length mismatch: '+m);
     genuine.delete(key);
   }
 }
 if(genuine.size)throw Error('missing integral matrices: '+genuine.size);
 return {radius,primitiveRows:rows.length,rowHeight:height,matrices:tested,rounding,histogram};
}
if(require.main===module)console.log(JSON.stringify(reconstruct()));
module.exports={reconstruct};
