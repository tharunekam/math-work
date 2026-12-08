'use strict';
const {system}=require('./restoration.cjs');
const C=new Uint8Array(4096);for(let i=1;i<4096;i++)C[i]=C[i&(i-1)]+1;
function capacity(id,word,t){
 const g=system(14,word),central=228-g.degree[0]-g.degree[1],links=t-central,missing=24-(55-links),max=1<<24,old=Array.from({length:12},(_,i)=>i+2),common=old.map(i=>g.bits[3|1<<i]),rootLinks=[0,1].map(r=>old.map(a=>old.reduce((m,b,j)=>m+(g.bits[(1<<r)|(1<<a)|(1<<b)]<<j),0))),remaining=[];
 const total=old.map((v,i)=>(common[i]?54:55)-g.degree[v]),mask=new Uint16Array(12);let tested=0;for(let s=(1<<missing)-1;s<max;){const tiny=s&-s,u=s+tiny,a=s&4095,b=s>>>12;s=(((u^s)>>>2)/tiny)|u;
  if(!a||!b||g.degree[0]+12-C[a]<54||g.degree[1]+12-C[b]<54)continue;tested++;
  let n=0,ok=true;for(let i=0;i<12;i++){const x=a>>i&1,y=b>>i&1;mask[i]=4095&~((1<<i)|(x?0:rootLinks[0][i]&~a)|(y?0:rootLinks[1][i]&~b));const d=C[mask[i]];n+=d;if(d<total[i]-2+x+y){ok=false;break;}}
  if(!ok||n<2*links)continue;
  const reject=[];for(const ex of(t===171?[-1]:Array.from({length:12},(_,i)=>i))){
    let reason=null;const allowed=mask.slice();for(let i=0;i<12;i++)for(let j=0;j<i;j++){const h=(common[i]&&common[j]?9:8)+Number(ex===i||ex===j)-g.codeg[old[i]][old[j]];if(h<0)reason=['oldCodegree',old[i],old[j],-h];if(h===0){allowed[i]&=~(1<<j);allowed[j]&=~(1<<i);}}
    for(let i=0;i<12;i++){const required=total[i]+Number(i===ex)-2+(a>>i&1)+(b>>i&1);if(C[allowed[i]]<required)reason=['row',old[i],C[allowed[i]],required];}
    if(allowed.reduce((ss,v)=>ss+C[v],0)<2*links)reason=['edges',allowed.reduce((ss,v)=>ss+C[v],0)/2,links];if(!reason)throw Error('unresolved '+[id,t,a,b,ex]);reject.push([ex,reason]);
  }remaining.push({absentA:a,absentB:b,reject});
 }
 return{id,t,tested,remaining};
}
module.exports={capacity};
