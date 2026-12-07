'use strict';
const {system,twinGroups}=require('./restoration.cjs');
function double172(id,word){
 const G=system(13,word),n=13,V=Array.from({length:n},(_,i)=>i),cl=[],tw=twinGroups(G,V);tw.forEach((t,k)=>t.forEach(v=>cl[v]=k));const refs=new Set,live=[];
 const st={flags:0,twin:0,initial:0,excess:0,bound:0,rowAdmitted:0},idx=(a,b)=>G.index[1<<a|1<<b];
 for(const t of G.points)for(const x of t){st.flags++;const [y,z]=t.filter(i=>i!==x),tag=cl[x]+','+[cl[y],cl[z]].sort((a,b)=>a-b).join(',');if(refs.has(tag))continue;refs.add(tag);st.twin++;
  if(G.degree[x]<40||V.some(i=>i!==y&&i!==z&&G.degree[i]<39)||G.codeg[y][z]>6)continue;
  const common=V.map(i=>i!==y&&i!==z),inT=V.map(v=>t.includes(v)),der=V.map(i=>G.degree[i]-Number(inT[i])),target=V.map(i=>(common[i]?53:55)-der[i]);
  const lo=new Int8Array(78),hard=new Int8Array(78),base=new Int8Array(78),tri=G.faces.filter((_,j)=>G.points[j]!==t),other=V.filter(i=>!inT[i]);st.initial++;
  for(const [p,[i,j]] of G.pairs.entries()){lo[p]=inT[i]&&inT[j]?2:0;hard[p]=common[i]&&common[j]?1:2;base[p]=(common[i]&&common[j]?9:common[i]||common[j]?8:6)-G.codeg[i][j]+Number(inT[i]&&inT[j]);}
  for(const extra of V){if((common[extra]?39:31)+1>der[extra])continue;st.excess++;
   const H=new Int8Array(78),L=lo.slice(),mn=new Int8Array(13),mx=new Int8Array(13),need=Int8Array.from(target,(v,i)=>v+Number(i===extra));let ok=true;
   for(const[p,[i,j]]of G.pairs.entries()){const u=Math.min(hard[p],base[p]+Number(i===extra||j===extra));if(u<L[p]){ok=false;break;}H[p]=lo[p]?2:u;}
   if(!ok)continue;st.bound++;let change=true;while(change&&ok){change=false;mn.fill(0);mx.fill(0);for(let k=0;k<78;k++){const[i,j]=G.pairs[k];mn[i]+=L[k];mn[j]+=L[k];mx[i]+=H[k];mx[j]+=H[k];}
    if(V.some(i=>mn[i]>need[i]||mx[i]<need[i])){ok=false;break;}
    for(let k=0;k<78;k++){const[i,j]=G.pairs[k],l=Math.max(L[k],H[k]+need[i]-mx[i],H[k]+need[j]-mx[j]),h=Math.min(H[k],L[k]+need[i]-mn[i],L[k]+need[j]-mn[j]);if(l>h){ok=false;break;}if(l>L[k]||h<H[k]){L[k]=l;H[k]=h;change=true;}}
    for(const f of tri){const slack=4-L[f[0]]-L[f[1]]-L[f[2]];if(slack<0){ok=false;break;}for(const k of f)if(H[k]>L[k]+slack){H[k]=L[k]+slack;change=true;}}
   }if(!ok)continue;st.rowAdmitted++;live.push([t,x,extra]);
  }
 }
 return{id,st,live};
}
module.exports={double172};
