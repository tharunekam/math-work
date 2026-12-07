function balanced129Signatures(placement,options129) {
 const {counts,doubles}=placement,kinds=[],target=counts.map((n,k)=>n*k);
 for(let d=1;d<=5;d++)for(const h of [1,2]){
   const n=h===1?counts[d]-doubles[d]:doubles[d];if(!n)continue;
   const choices=options129(counts,d,h).filter(v=>{
     const incoming=v.reduce((s,x)=>s+x,0);
     return incoming>=Math.min(4,11-d-2*h)&&incoming<=11-d;
   });
   if(!choices.length)return {nodes:0,solutions:[]};
   kinds.push({d,h,n,choices});
 }
 kinds.sort((a,b)=>a.choices.length-b.choices.length||a.d-b.d||a.h-b.h);
 const queue=kinds.flatMap((x,g)=>Array(x.n).fill(g)),used=Array(7).fill(0),flow=Array.from({length:7},()=>Array(7).fill(0));
 const selected=[],solutions=[];let nodes=0;
 function dfs(i,minimum){
   nodes++;
   if(i===queue.length){
     if(used.every((v,d)=>v===target[d])){
       solutions.push(queue.map((g,j)=>{const k=kinds[g];return {d:k.d,h:k.h,input:k.choices[selected[j]].slice()};}));
     }
     return;
   }
   const g=queue[i],{d,choices}=kinds[g];const beyond=i+1<queue.length&&queue[i+1]===g;
   for(let t=minimum;t<choices.length;t++){
     const x=choices[t];let ok=true;
     for(let a=1;a<=5;a++){
       if(used[a]+x[a]>target[a]){ok=false;break;}
       if(a===d){if((flow[a][a]+x[a])*2>counts[a]*(counts[a]-1)){ok=false;break;}}
       else if(flow[a][d]+flow[d][a]+x[a]>counts[a]*counts[d]){ok=false;break;}
     }
     if(!ok)continue;
     for(let a=1;a<=5;a++){used[a]+=x[a];flow[a][d]+=x[a];}
     selected.push(t);dfs(i+1,beyond?t:0);selected.pop();
     for(let a=1;a<=5;a++){used[a]-=x[a];flow[a][d]-=x[a];}
   }
 }
 dfs(0,0);return {nodes,solutions};
}
module.exports={balanced129Signatures};