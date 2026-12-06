'use strict';
function stabilityAudit(){
 const assert=(v,s)=>{if(!v)throw Error(s)};
 const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 const lines=[];
 for(let a=1;a<8;a++)for(let b=a+1;b<8;b++){const L=[a,b,a^b].sort((x,y)=>x-y);if(a===L[0]&&b===L[1])lines.push(L);}
 const es=lines.flatMap(([a,b,c])=>[[a,b],[a,c],[b,c]]);
 const e=(a,b)=>a===0||b===0?0:1<<es.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
 const planes=[];
 for(let i=0;i<7;i++){const [a,b]=lines[i];for(let z=0;z<8;z++){
  const P=[z,z^a,z^b,z^a^b].sort((x,y)=>x-y);
  if(z!==P[0])continue;
  planes.push({i,ms:P.map((_,k)=>{const [x,y,w]=P.filter((_,j)=>j!==k);return e(x,y)^e(x,w)^e(y,w)})});
 }}
 const pencils=Array.from({length:7},(_,i)=>lines.map((L,j)=>L.includes(i+1)?j:-1).filter(j=>j>=0));
 const key=(g,L)=>L.reduce((a,b,i)=>a|(((g>>(3*b))&7)<<(3*i)),0);
 const ts=[0,1],P=ts.map(()=>pencils.map(()=>new Uint32Array(512))),A=ts.map(()=>[]);
 for(let g=0;g<1<<21;g++){
  let z=0,o=0;
  for(const p of planes){let a=par(g&p.ms[0]);if(par(g&p.ms[1])===a&&par(g&p.ms[2])===a&&par(g&p.ms[3])===a){if(a)o|=1<<p.i;else z|=1<<p.i;}}
  for(let i=0;i<2;i++)if((z&ts[i])===z&&!(o&ts[i])){
   A[i].push(g);
   for(let l=0;l<7;l++)P[i][l][key(g,pencils[l])]++;
  }
 }
 const result=[],J0=1257n**7n;
 let rationalChecks=0;
 for(let i=0;i<2;i++){
  const maxima=Array(8).fill(0n),num=Array(8).fill(0),examples=Array(8).fill(null);
  for(const g of A[i]){
   let r=0;
   for(let l=0;l<7;l++)if(((g>>(3*l))&7)!==((ts[i]&(1<<l))?0:7))r++;
   const fs=P[i].map((p,l)=>p[key(g,pencils[l])]),v=fs.reduce((a,b)=>a*BigInt(b),1n);
   num[r]++;
   if(v>maxima[r]){maxima[r]=v;examples[r]={g,fs};}
   assert(v*6n**BigInt(r)*(i===1?28n:1n)<=J0*5n**BigInt(r)*(i===1?27n:1n),"rational deviation bound");
   rationalChecks++;
  }
  result.push({t:ts[i],maxima:maxima.map(String),num,examples});
 }
 assert(BigInt(result[0].maxima[0])===J0,"zero deviation maximum");
 assert(result[1].num[0]===0&&result[1].num[1]===0,"nonzero syndrome requires two deviations");
 const all=Array.from({length:8},(_,i)=>[BigInt(result[0].maxima[i]),BigInt(result[1].maxima[i])].reduce((a,b)=>a>b?a:b));
 for(let i=0;i<8;i++)assert(all[i]*6n**BigInt(i)<=J0*5n**BigInt(i),"table arithmetic");
 return {graphs:1<<21,accepted:A.map(x=>x.length),jointProducts:A[0].length+A[1].length,rationalChecks,result,all:all.map(String)};
}
console.log(JSON.stringify(stabilityAudit()));
