"use strict";
const {visit}=require("./exact-energy-path");
function context(n,L,g,mode="row"){
 const m=n-1;if(!["row","past","left"].includes(mode)||g.unit!==1000000)throw Error("Gram input");
 let radius=0;while((radius+1)*(radius+2)<=L)radius++;const rows=Array(n),charges=Array(n);
 function primitive(i,key){const u=key%(L+1),mask=(key-u)/(L+1),old=Math.max(0,i-radius);let p=old*(old+1)/2-i*(i+1)/2;
  for(let d=Math.max(1,i+1-radius);d<=Math.min(m,i+radius);d++)if(mask&(1<<(d-i-1+radius)))p+=d;
  if(p<0||2*p>L)throw Error("primitive area");return p;}
 const stats=visit(n,L,(i,cur,next,edges)=>{rows[i]={keys:cur,next,edges:Int32Array.from(edges),P:Float64Array.from(next,key=>primitive(i,key))};});
 if(stats.terminals!==1)throw Error("exact energy terminal");
 const largest=Math.max(...g.gram.flat().map(Math.abs),...g.off.map(Math.abs),...g.diagTwice.map(Math.abs));
 if(!Number.isSafeInteger(largest*(n+8)*L*L*16))throw Error("signed Gram accumulation width");
 for(let i=1;i<=m;i++){
  const z=rows[i];if(i===m){charges[i]=new Float64Array(z.edges.length/3);continue;}
  let pre=new Float64Array(1),suf=new Float64Array(1);
  for(let h=1;h<i;h++){const v=rows[h],target=new Float64Array(v.next.length).fill(-Infinity);
   const price=mode==="past"?(h+i===m?0:2*g.gram[i][h]-g.off[i]-g.off[h]):g.gram[i][h];
   for(let e=0;e<v.edges.length;e+=3){const a=v.edges[e],b=v.edges[e+1],x=pre[a];if(x>target[b])target[b]=x;}
   for(let j=0;j<target.length;j++)target[j]+=price*v.P[j];pre=target;
  }
  if(mode==="row")for(let h=m;h>i;h--){const v=rows[h],target=new Float64Array(v.keys.length).fill(-Infinity),price=h===m?0:g.gram[i][h];
   for(let j=0;j<suf.length;j++)suf[j]+=price*v.P[j];
   for(let e=0;e<v.edges.length;e+=3){const a=v.edges[e],b=v.edges[e+1],x=suf[b];if(x>target[a])target[a]=x;}suf=target;
  }
  const raw=charges[i]=new Float64Array(z.edges.length/3);
  for(let e=0;e<z.edges.length;e+=3){const a=z.edges[e],b=z.edges[e+1],p=z.P[b];
   if(!p||(mode==="row"&&suf[b]===-Infinity))continue;
   const v=mode==="past"?g.diagTwice[i]*p*p+L*g.off[i]*p+2*p*pre[a]:mode==="left"?2*p*(g.gram[i][i]*p+2*pre[a]):2*p*(g.gram[i][i]*p+pre[a]+suf[b]);
   if(!Number.isSafeInteger(v))throw Error("edge Gram numerator");raw[e/3]=v;
  }
 }
 function layer(i,keys,next,edges,num=3,den=5){const row=rows[i];if(keys.length!==row.keys.length||next.length!==row.next.length||edges.length!==row.edges.length||keys.some((v,j)=>v!==row.keys[j])||next.some((v,j)=>v!==row.next[j])||edges.some((v,j)=>v!==row.edges[j]))throw Error("edge identity");
  const div=2*num*n*n;return Int32Array.from(charges[i],v=>{const top=den*v,x=Math.ceil(top/div);if(!Number.isSafeInteger(top)||Math.abs(x)>=2**31||BigInt(x)*BigInt(div)<BigInt(top))throw Error("edge rounding");return x;});}
 return {rows,charges,layer,stats,used:(i,key)=>({p:primitive(i,key)})};
}
module.exports={context};