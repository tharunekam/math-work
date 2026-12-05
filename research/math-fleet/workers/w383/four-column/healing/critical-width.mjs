function zeroGraph(width,phi){
 const n=1<<width,mask=n-1;const slack=(s,v)=>phi[(s>>1)&127]+7*(4-pop(s&15))-11-phi[(v>>1)&127];
 function pop(s){return (s&1)+((s>>1)&1)+((s>>2)&1)+((s>>3)&1)}
 const tail=new Int32Array(4*n),sz=new Uint8Array(n),ind=new Int32Array(n);
 for(let s=0;s<n;s++){for(let l=0;l<2;l++)for(let r=0;r<((s>>(width-1))?1:2);r++){
   const v=(((s<<1)|l)^ (s|((s>>1)|(r<<(width-1)))))&mask, d=slack(s,v);if(d<0)throw Error('slack');if(d)continue;
   tail[4*s+sz[s]++]=v;ind[v]++;}}
 const starts=new Int32Array(n+1);for(let i=0;i<n;i++)starts[i+1]=starts[i]+ind[i];
 const cursor=starts.slice(0,n),back=new Int32Array(starts[n]);
 for(let s=0;s<n;s++)for(let j=0;j<sz[s];j++){const v=tail[4*s+j];back[cursor[v]++]=s;}
 const used=new Uint8Array(n),order=[],stack=[];
 for(let s=0;s<n;s++)if(!used[s]){used[s]=1;stack.push([s,0]);while(stack.length){let top=stack.at(-1),v=top[0];if(top[1]>=sz[v]){order.push(v);stack.pop();continue;}let w=tail[4*v+top[1]++];if(!used[w]){used[w]=1;stack.push([w,0]);}}}
 const ids=new Int32Array(n).fill(-1),groups=[];
 while(order.length){const a=order.pop();if(ids[a]>=0)continue;const id=groups.length,g=[];ids[a]=id;stack.push(a);while(stack.length){let v=stack.pop();g.push(v);for(let j=starts[v];j<starts[v+1];j++){const w=back[j];if(ids[w]<0){ids[w]=id;stack.push(w);}}}groups.push(g);}
 const labels=[14,3,13,5,12,7,9],comp=[];
 for(let a=0;a<groups.length;a++){const g=groups[a];if(g.length===1&&!Array.from(tail.subarray(4*g[0],4*g[0]+sz[g[0]])).includes(g[0]))continue;
   let good=true,inr=0;for(const v of g)for(let j=0;j<sz[v];j++){const w=tail[4*v+j];if(ids[w]!==a)continue;inr++;const ph=labels.indexOf(v&15);if(ph<0||labels[(ph+1)%7]!=(w&15))good=false;}
   comp.push({size:g.length,internalEdges:inr,seven:good,labels:[...new Set(g.map(s=>s&15))].sort((a,b)=>a-b),first:g[0]});}

 let exact=null;
 if(width===11){
   if(comp.length!==1||!comp[0].seven)throw Error('critical graph');
   const goodId=ids[comp[0].first],rank=new Int32Array(n);
   let changed=true;
   for(let round=0;changed;round++){
     if(round>n)throw Error('nongood cycle');changed=false;
     for(let s=0;s<n;s++)for(let j=0;j<sz[s];j++){const v=tail[4*s+j],bad= +(ids[s]!==goodId||ids[v]!==goodId);
       if(rank[v]<rank[s]+bad){rank[v]=rank[s]+bad;changed=true;}
     }
   }
   const cap=Math.max(...rank),component=groups[goodId].slice().sort((a,b)=>a-b);
   let factor=0,totalTransitions=0;
   for(let s=0;s<n;s++)for(let l=0;l<2;l++)for(let r=0;r<((s>>(width-1))?1:2);r++){
     const v=(((s<<1)|l)^(s|((s>>1)|(r<<(width-1)))))&mask,d=slack(s,v);
     const bad=+(d!==0||ids[s]!==goodId||ids[v]!==goodId);
     if(d>0)factor=Math.max(factor,Math.ceil((bad+rank[s]-rank[v])/d));
     else if(bad+rank[s]>rank[v])throw Error('rank');totalTransitions++;
   }
   exact={component,rank:Array.from(rank),cap,factor,totalTransitions};
 }
 return {width,totalEdges:starts[n],components:comp,exact};
}
const phi=[0,7,6,13,8,15,9,13,2,9,5,12,11,13,13,11,0,7,7,14,9,15,15,12,8,10,8,15,11,12,12,15,0,7,8,15,8,15,15,14,8,15,8,15,15,12,12,15,1,8,10,15,11,15,11,12,3,10,5,12,10,15,10,11,0,7,6,13,8,15,9,13,2,9,5,12,11,13,13,11,0,7,7,14,9,15,15,12,8,10,8,15,10,12,10,15,4,10,8,15,8,15,9,14,2,9,5,12,11,15,13,11,0,7,9,15,9,15,11,12,3,10,8,15,10,12,10,11];
const results=Array.from({length:10},(_,j)=>zeroGraph(8+j,phi));
console.log(JSON.stringify(results,null,2));
