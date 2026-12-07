"use strict";
function audit(p){
 const q=p**3, md=x=>(x%p+p)%p, code=(x,y,z)=>md(x)+p*md(y)+p*p*md(z);
 const v=Array.from({length:q},(_,i)=>[i%p,Math.floor(i/p)%p,Math.floor(i/(p*p))]);
 const scale=(a,k)=>code(...v[a].map(x=>k*x)), add=(a,b)=>code(...v[a].map((x,i)=>x+v[b][i])), sub=(a,b)=>code(...v[a].map((x,i)=>x-v[b][i]));
 const G=Array.from({length:p},(_,i)=>code(i,i*i,i*i*i));
 const sec=new Set();
 for(let a=0;a<p;a++)for(let b=0;b<p;b++)if(a!==b)sec.add(sub(G[a],G[b]));
 const cls=g=>Math.min(g,scale(g,-1));
 const ordinary=g=>g!==0&&(v[g][0]||v[g][1])&&!sec.has(g);
 const groups=new Map(), small=new Map(), overlap=new Map(),sameSupport=new Map();
 const pairs=[];for(let a=0;a<p;a++)for(let b=a;b<p;b++)pairs.push([a,b,add(G[a],G[b])]);
 for(let i=0;i<pairs.length;i++)for(let j=0;j<i;j++){
   const [a,b,x]=pairs[i],[c,d,y]=pairs[j],g=cls(sub(x,y));
   if(!ordinary(g))continue;
   const support=[...new Set([a,b,c,d])].sort((x,y)=>x-y),key=support.join(",");
   const dest=support.length===4?groups:small;
   if(!dest.has(g))dest.set(g,[]);
   dest.get(g).push(support);
   if(support.length===4){
     if(!sameSupport.has(key))sameSupport.set(key,[]);
     sameSupport.get(key).push(g);
   }
 }
 for(const family of sameSupport.values()){
   for(let i=0;i<family.length;i++)for(let j=0;j<i;j++){
     if(family[i]===family[j])throw Error("two pairings in one sign class");
     const a=Math.min(family[i],family[j]),b=Math.max(family[i],family[j]),key=a*q+b;
     overlap.set(key,(overlap.get(key)||0)+1);
   }
 }
 let nClass=0,maxDegree=0,maxSmall=0,lower=Infinity,upper=0;
 for(let g=1;g<q;g++)if(cls(g)===g&&ordinary(g)){
   nClass++;
   const four=groups.get(g)||[], rest=small.get(g)||[];
   maxSmall=Math.max(maxSmall,rest.length);
   const degree=new Array(p).fill(0);for(const edge of [...four,...rest])for(const x of edge)degree[x]++;
   maxDegree=Math.max(maxDegree,...degree);lower=Math.min(lower,four.length);upper=Math.max(upper,four.length);
 }
 let maxPair=0;for(const z of overlap.values())maxPair=Math.max(maxPair,z);
 if(nClass!==(q-1-(p-1)-p*(p-1))/2||maxDegree>2||maxSmall>4||maxPair>1)throw Error("field bounds");
 const forms=new Set();
 for(const sign of [1,-1])for(let a=1;a<p;a++)for(let b=0;b<p;b++){
   const col=[code(sign*a,sign*2*a*b,sign*3*a*b*b),code(0,sign*a*a,sign*3*a*a*b),code(0,0,sign*a**3)];
   forms.add(col.join(","));
   for(let t=0;t<p;t++){
     const w=add(add(scale(col[0],t),scale(col[1],t*t)),scale(col[2],t**3));
     if(w!==scale(sub(G[md(a*t+b)],G[b]),sign))throw Error("stabilizer");
   }
 }
 if(forms.size!==2*p*(p-1))throw Error("stabilizer size");
 return {p,ordinary_sign_classes:nClass,four_site_support_range:[lower,upper],max_smaller_supports:maxSmall,max_local_degree:maxDegree,max_common_four_supports:maxPair,verified_linear_orientations:forms.size};
}
console.log(JSON.stringify([7,11,13,17,19,23,29,31].map(audit),null,2));
