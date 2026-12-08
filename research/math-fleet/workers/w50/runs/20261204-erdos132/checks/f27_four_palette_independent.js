'use strict';
function secondReplay(data){
const mod=x=>((x%3)+3)%3, coeff=n=>[n%3,Math.floor(n/3)%3,Math.floor(n/9)%3], enc=a=>mod(a[0])+3*mod(a[1])+9*mod(a[2]);
const sub=(a,b)=>enc(coeff(a).map((x,i)=>x-coeff(b)[i]));
const mul=(a,b)=>{let [x,y,z]=coeff(a),[u,v,w]=coeff(b),c3=y*w+z*v,c4=z*w;return enc([x*u+c3,x*v+y*u+c3+c4,x*w+y*v+z*u+c4]);};
const q=27,N=729;
const S=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>sub(a,b)));
const forms={split:(x,y)=>mul(x,y),anisotropic:(x,y)=>sub(mul(x,x),mul(2,mul(y,y)))};
const output={forms:{}};
for(const [name,Q] of Object.entries(forms)){
const norms=Array.from({length:N},(_,i)=>Q(Math.floor(i/q),i%q));
const diff=(a,b)=>norms[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]];
let nodes=0,checks=0,greedyHistogram={},records=[];
for(const row of data.forms[name].records){
const P=new Set(row.palette),V=Array.from({length:N},(_,i)=>i).filter(i=>P.has(norms[i])),L=V.length;
const adj=V.map(a=>V.map(b=>P.has(diff(a,b))));
let count=0;
function has(k,C){
 count++;
 if(k===0)return true;
 if(C.length<k)return false;
 for(let i=0;i<=C.length-k;i++){
  const v=C[i], next=C.slice(i+1).filter(u=>adj[v][u]);
  if(has(k-1,next))return true;
 }
 return false;
}
const all=V.map((_,i)=>i);
if(has(row.maximum,all)||!has(row.maximum-1,all))throw Error("max mismatch "+name+":"+row.palette);
nodes+=count;
const colors=Array(L).fill(-1),degree=adj.map(a=>a.filter(Boolean).length);
for(let i=0;i<L;i++){
 let v=-1,sat=-1,deg=-1;
 for(let j=0;j<L;j++)if(colors[j]<0){let set=new Set();for(let k=0;k<L;k++)if(adj[j][k]&&colors[k]>=0)set.add(colors[k]);if(set.size>sat||set.size===sat&&degree[j]>deg){v=j;sat=set.size;deg=degree[j];}}
 let used=new Set();for(let k=0;k<L;k++)if(adj[v][k]&&colors[k]>=0)used.add(colors[k]);let c=0;while(used.has(c))c++;colors[v]=c;
}
const ccount=Math.max(...colors)+1;greedyHistogram[ccount]=(greedyHistogram[ccount]||0)+1;
for(let j=0;j<L;j++)for(let k=0;k<j;k++){checks++;if(colors[j]===colors[k]&&adj[j][k])throw Error("invalid coloring");}
records.push({palette:row.palette,maximum:row.maximum,searchNodes:count,colors:ccount});
}
output.forms[name]={nodes,checks,greedyHistogram,records};
}
return output;
}
console.log(JSON.stringify(secondReplay(require('./f27_four_palette.json')),null,2));
