'use strict';
const {system} = require('./restoration.cjs');
function prepareCore(word,outsiders){
  const g=system(13,word),q=g.points.length,N=Array.from({length:13},(_,i)=>!outsiders.includes(i));
  const S=q-171,base=[],hard=[],b=N.map((v,i)=>(v?53:55)-g.degree[i]),scope=[];
  for(const[i,j]of g.pairs){const d=(N[i]&&N[j]?9:N[i]||N[j]?8:6)-g.codeg[i][j];base.push(d);hard.push(N[i]&&N[j]?1:2);}
  const inc=Array.from({length:13},(_,i)=>g.pairs.map(([u,v],p)=>u===i||v===i?p:-1).filter(j=>j>=0));
  return{g,N,q,S,base,hard,b,inc};
}
function coreFilter(z,callback){
  const {g,N,q,S,base,hard,b,inc}=z;const e=new Int8Array(13),st={profiles:0,admitted:0,intervals:0},results=[];
  const L=new Int8Array(78),H=new Int8Array(78),need=new Int8Array(13),dmin=new Int8Array(13),dmax=new Int8Array(13);
  function assignProfile(){
    st.profiles++;let sum=0;dmax.fill(0);L.fill(0);for(let i=0;i<13;i++)need[i]=b[i]+e[i];
    for(let k=0;k<78;k++){const [i,j]=g.pairs[k],c=Math.min(hard[k],base[k]+e[i]+e[j]);if(c<0)return;H[k]=c;sum+=c;dmax[i]+=c;dmax[j]+=c;}
    if(sum<261-q||dmax.some((v,i)=>v<need[i]))return;st.admitted++;
    const prop=()=>{let change=true;while(change){change=false;dmin.fill(0);dmax.fill(0);for(let k=0;k<78;k++){const[u,v]=g.pairs[k];dmin[u]+=L[k];dmin[v]+=L[k];dmax[u]+=H[k];dmax[v]+=H[k];}
      for(let i=0;i<13;i++)if(dmin[i]>need[i]||dmax[i]<need[i])return false;
      for(let k=0;k<78;k++){const[u,v]=g.pairs[k],lo=Math.max(L[k],H[k]+need[u]-dmax[u],H[k]+need[v]-dmax[v]),hi=Math.min(H[k],L[k]+need[u]-dmin[u],L[k]+need[v]-dmin[v]);if(lo>hi)return false;
        if(lo>L[k]||hi<H[k]){L[k]=lo;H[k]=hi;change=true;}}
      for(const [a,b,c]of g.faces){const slack=4-L[a]-L[b]-L[c];if(slack<0)return false;for(const k of [a,b,c])if(H[k]>L[k]+slack){H[k]=L[k]+slack;change=true;}}
    }return true;};
    if(!prop())return;
    st.intervals++;
    callback(e,L,H,need,prop);
  }
  function enumE(i,rem){if(i===12){e[i]=rem;assignProfile();return;}for(let v=0;v<=rem;v++){e[i]=v;enumE(i+1,rem-v);}}
  enumE(0,S);return st;
}
module.exports={prepareCore,coreFilter};
