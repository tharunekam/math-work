"use strict";
const rank=[0,375,60,40,210,85,45,20,0,360,60,65,195,85,0,50,0,375,60,25,210,85,45,35,0,345,60,65,165,85,30,50,0,375,60,40,210,85,45,5,0,360,60,65,195,85,15,50,0,375,60,10,210,85,45,35,0,330,60,65,180,85,30,50], good=new Set([28,57,78,103,115]);
const evol=a=>a.slice(2).map((_,j)=>a[j]^(a[j+1]|a[j+2]));
function e(bit){return 5*(1-bit)-2;}
for(let mask=0;mask<128;mask++){
 const x=Array.from({length:7},(_,i)=>(mask>>i)&1),y=evol(x),z=evol(y);
 const RHS=84*e(x[1])+63*e(y[1])+13*e(z[0])+rank[mask>>1];
 if(15*Number(!good.has(mask))+rank[mask&63]>RHS)throw Error("certificate "+mask);
}
function rowData(word){
 let a=Array.from(word,Number), excess=[], B=0,n=a.length;
 for(let j=0;j<n;j++){let u=0;for(let k=0;k<7;k++)u|=a[(j+k)%n]<<k;B+=Number(!good.has(u));}
 for(let t=0;t<3;t++){excess.push(a.reduce((sum,x)=>sum+e(x),0));a=a.map((x,j)=>a[(j+n-1)%n]^(x|a[(j+1)%n]));}
 return {word,excess,B};
}
const dual=["10010011","100100111","01110011"].map(rowData),mult=[1,1,3];
const dualTotals=[0,1,2].map(i=>dual.reduce((s,c,j)=>s+mult[j]*c.excess[i],0));
const dualBad=dual.reduce((s,c,j)=>s+mult[j]*c.B,0);
const two=rowData("1111100100");
if(dualTotals.join()!=="3,3,3"||dualBad!==32||two.excess[0]!==0||two.excess[1]!==0||two.B!==10)throw Error("sharpness");
console.log(JSON.stringify({words:128,rankMax:Math.max(...rank),dual,mult,dualTotals,dualBad,two,errors:0}));
