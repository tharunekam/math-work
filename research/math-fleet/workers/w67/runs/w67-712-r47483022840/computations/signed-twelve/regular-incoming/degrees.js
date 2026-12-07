function placementsRegular(isolates) {
 const result=[],counts=Array(7).fill(0),singles=Array(7).fill(0),doubles=Array(7).fill(0);
 function mark(d,i,s,t){if(d===6){if(i+s+t===0)result.push({counts:counts.slice(),singles:singles.slice(),doubles:doubles.slice()});return;}
   for(let a=0;a<=Math.min(i,counts[d]);a++)for(let b=0;b<=Math.min(s,counts[d]-a);b++){
     const c=counts[d]-a-b;if(c>t)continue;singles[d]=b;doubles[d]=c;mark(d+1,i-a,s-b,t-c);
   }
 }
 function hist(d,n,f){if(d===6){if(!n&&!f)mark(1,isolates,9-2*isolates,3+isolates);return;}
   const c=d*(d-1)/2;for(let j=0;j<=n&&c*j<=f;j++){counts[d]=j;hist(d+1,n-j,f-c*j);}
 }hist(1,12,86);return result;
}
function options129(counts,d,h) {
 const n=12,goal=24-2*h-d*(d-1)/2,arr=Array(7).fill(0),out=[];
 const minIn=Math.min(4,11-d-2*h);
 function visit(k,nIn,weight){
   if(k===7){if(weight===goal&&nIn>=minIn&&nIn+d<=11)out.push(arr.slice());return;}
   const max=Math.min(counts[k]-Number(k===d),11-d-nIn);
   for(let a=0;a<=max&&weight+a*(k-1)<=goal;a++){arr[k]=a;visit(k+1,nIn+a,weight+a*(k-1));}
 }
 visit(1,0,0);return out;
}

function balancedRegular(placement,options129,accept) {
 const {counts,singles,doubles}=placement,kinds=[],target=counts.map((n,k)=>n*k);
 for(let d=1;d<=5;d++)for(const h of [0,1,2]){
   const n=h===0?counts[d]-singles[d]-doubles[d]:h===1?singles[d]:doubles[d];if(!n)continue;
   const choices=options129(counts,d,h).filter(v=>{
     const incoming=v.reduce((s,x)=>s+x,0);
     return incoming>=Math.min(4,11-d-2*h)&&incoming<=11-d;
   });
   if(!choices.length)return {nodes:0,number:0};
   kinds.push({d,h,n,choices});
 }
 kinds.sort((a,b)=>a.choices.length-b.choices.length||a.d-b.d||a.h-b.h);
 const queue=kinds.flatMap((x,g)=>Array(x.n).fill(g)),used=Array(7).fill(0),flow=Array.from({length:7},()=>Array(7).fill(0));
 const selected=[];let nodes=0,number=0;
 function dfs(i,minimum){
   nodes++;
   if(i===queue.length){
     if(used.every((v,d)=>v===target[d])){
       number++; if(accept)accept(queue.map((g,j)=>{const k=kinds[g];return {d:k.d,h:k.h,input:k.choices[selected[j]].slice()};}));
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
 dfs(0,0);return {nodes,number};
}

module.exports={placementsRegular,balancedRegular,options129};
