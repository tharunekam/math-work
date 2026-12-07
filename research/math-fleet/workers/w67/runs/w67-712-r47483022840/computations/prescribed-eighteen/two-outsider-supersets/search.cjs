function twoOutScreen(K,u,v,target=481,first=true) {
 const points=Array.from({length:16},(_,i)=>i).filter(i=>i!==u&&i!==v),E=new Set(K),t=(a,b,c)=>1<<a|1<<b|1<<c;
 const degree=points.map(i=>K.reduce((s,k)=>s+ +!!(k&1<<i),0));
 // A common point needs full degree at least target-P(17,13)=79.
 const capacity=degree.map(d=>d+1+13+4-(target-402));
 if(capacity.some(d=>d<0))return {feasible:false,nodes:0};
 const dmask=points.map(i=>points.map(j=>(E.has(t(i,j,u))?1:0)|(E.has(t(i,j,v))?2:0)));
 const f=points.map(i=>+E.has(t(i,u,v))),pop=[0,1,1,2],order=points.map((x,i)=>i).sort((a,b)=>capacity[a]-capacity[b]||dmask[b].reduce((s,x)=>s+pop[x],0)-dmask[a].reduce((s,x)=>s+pop[x],0)),B=new Int8Array(14).fill(-1),load=new Uint8Array(14),budget=K.length+161-target;
 let nodes=0,ans=null,solutions=0;
 function rec(k,cost,near){nodes++;const bonus=Math.max(0,2-near);
  if(cost>budget+bonus)return; if(k===14){solutions++;if(!ans)ans={outsiders:[u,v],nondoubled:[...B],points,forcedScore:K.length+161-cost+bonus};return;}
  let bound=0,viable=[],choice=order[k],minChoices=5;
  for(let j=k;j<14;j++){const i=order[j],poss=[];for(let b=0;b<4;b++){let h=0,ok=true;
    for(let l=0;l<k;l++){const a=order[l];if(dmask[i][a]&~(b|B[a])){h++;if(load[a]>=capacity[a]){ok=false;break;}}}
    if(ok&&h+pop[b]<=capacity[i])poss.push([b,h+pop[b]]);}
   if(!poss.length)return;
   bound+=Math.min(...poss.map(x=>x[1]));if(poss.length<minChoices){minChoices=poss.length;choice=i;viable=poss;}
  }if(cost+bound>budget+bonus)return;
  let j=order.indexOf(choice);[order[j],order[k]]=[order[k],order[j]];
  for(const [b,add] of viable.sort((a,b)=>a[1]-b[1])){const touched=[];for(let l=0;l<k;l++){const a=order[l];if(dmask[choice][a]&~(b|B[a])){load[a]++;touched.push(a);}}
   B[choice]=b;load[choice]=add;rec(k+1,cost+add,near+ +(b===0&&f[choice]));B[choice]=-1;for(const a of touched)load[a]--;if(first&&ans)break;}
  [order[j],order[k]]=[order[k],order[j]];
 }
 rec(0,0,0);return {feasible:!!ans,ans,nodes,solutions};
}
function heredBatch(words,lo,hi){
 let T=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)T.push(1<<i|1<<j|1<<k);
 let tested=0,pass=0,nodes=0,flags=[];for(let o=lo;o<hi;o++){const K=T.filter((t,i)=>words[o][i]==='1');if(K.length!==335)throw Error('data');for(let u=0;u<16;u++)for(let v=u+1;v<16;v++){const x=twoOutScreen(K,u,v);tested++;nodes+=x.nodes;if(x.feasible){pass++;flags.push([o,u,v]);}}}
 return {lo,hi,tested,pass,nodes,flags};
}
module.exports={twoOutScreen,heredBatch};
