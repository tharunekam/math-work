'use strict';
function jointPencil(){
 const assert=(v,s)=>{if(!v)throw Error(s)};
 const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 const es=[];for(let a=1;a<8;a++)for(let b=a+1;b<8;b++)es.push([a,b]);
 const ei=(a,b)=>es.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
 const e=(a,b)=>a===0||b===0?0:1<<ei(a,b);
 const lines=[],planes=[];
 for(let a=1;a<8;a++)for(let b=a+1;b<8;b++){
  const L=[a,b,a^b].sort((x,y)=>x-y);
  if(a!==L[0]||b!==L[1])continue;
  const li=lines.length;lines.push(L);
  for(let z=0;z<8;z++){
   const P=[z,z^a,z^b,z^a^b].sort((x,y)=>x-y);
   if(z!==P[0])continue;
   planes.push({li,ms:P.map((_,k)=>{const [x,y,w]=P.filter((_,j)=>j!==k);return e(x,y)^e(x,w)^e(y,w)})});
  }
 }
 const coords=Array.from({length:7},(_,i)=>lines.filter(L=>L.includes(i+1)).flatMap(([a,b,c])=>[ei(a,b),ei(a,c),ei(b,c)]));
 assert(coords.every(c=>new Set(c).size===9),"pencil coords");
 const key=(g,c)=>c.reduce((a,b,i)=>a|(((g>>b)&1)<<i),0);
 const accepted=[[],[]],ts=[0,1];
 const profiles=ts.map(()=>coords.map(()=>new Uint32Array(512)));
 for(let g=0;g<1<<21;g++){
  let z=0,o=0;
  for(const p of planes){const a=par(g&p.ms[0]);if(par(g&p.ms[1])===a&&par(g&p.ms[2])===a&&par(g&p.ms[3])===a){if(a)o|=1<<p.li;else z|=1<<p.li;}}
  for(let i=0;i<2;i++)if((z&ts[i])===z&&!(o&ts[i])){
   accepted[i].push(g);for(let l=0;l<7;l++)profiles[i][l][key(g,coords[l])]++;
  }
 }
 const receipts=[];
 for(let i=0;i<2;i++){
  const P=profiles[i],maxes=P.map(p=>Math.max(...p)),independent=maxes.reduce((a,b)=>a*BigInt(b),1n);
  let max=0n,second=0n,count=0,examples=[];
  for(const g of accepted[i]){
   const factors=P.map((p,l)=>p[key(g,coords[l])]);
   const product=factors.reduce((a,b)=>a*BigInt(b),1n);
   if(product>max){second=max;max=product;count=1;examples=[{g,factors}];}
   else if(product===max){count++;if(examples.length<8)examples.push({g,factors});}
   else if(product>second)second=product;
  }
  assert(accepted[i].length===(i===0?325311:321618),"unconditional");
  assert(independent===(i===0?1257n**7n:1150n**3n*1059n**4n),"individual maxima");
  receipts.push({template:ts[i],accepted:accepted[i].length,individualMaxima:maxes,independent:independent.toString(),jointMax:max.toString(),second:second.toString(),maximizers:count,examples,mean:Math.pow(Number(max),1/7),deficit:1-Math.log2(Number(max))/84});
 }
 assert(receipts[0].maximizers===1&&receipts[0].examples[0].g===(1<<21)-1,"unique zero-syndrome joint optimum");
 assert(BigInt(receipts[1].jointMax)<BigInt(receipts[1].independent),"strict nonzero-syndrome conflict");
 return {normalizedGraphs:1<<21,planeTests:14*(1<<21),pencilProfileUpdates:7*(accepted[0].length+accepted[1].length),jointProductChecks:accepted[0].length+accepted[1].length,receipts};
}
console.log(JSON.stringify(jointPencil()));
