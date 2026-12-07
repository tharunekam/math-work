function filterDegreeSkeletonsA(input){
 function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
 function* combos(vertices,k,start=0,prefix=[]){
   if(k===0){yield prefix;return;}
   for(let j=start;j<=vertices.length-k;j++)yield* combos(vertices,k-1,j+1,prefix.concat(vertices[j]));
 }
 function partitions(support){
   const answer=[];
   function walk(remaining,holes){
     if(!remaining.length){answer.push(holes);return;}
     const first=remaining[0];
     for(const two of combos(remaining.slice(1),2)){
       const hole=(1<<first)|(1<<two[0])|(1<<two[1]);
       walk(remaining.filter(v=>!(hole>>v&1)),holes.concat(hole));
     }
   }
   walk(support,[]);return answer;
 }
 const triples=[],quads=[],pairs=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
   pairs.push([i,j]);
   for(let k=j+1;k<6;k++){
     triples.push([i,j,k]);
     for(let l=k+1;l<6;l++)quads.push([i,j,k,l]);
   }
 }
 const d=[3,3,4,4,4,4];
 const result=[];
 for(const item of input.isolates){
   const [iC,iQ,iP]=item.isolates,iso=Array(12).fill(false);
   for(let j=0;j<iC;j++)iso[j]=true;
   for(let j=0;j<iQ;j++)iso[2+j]=true;
   for(let j=0;j<iP;j++)iso[6+j]=true;
   const support=Array.from({length:12},(_,v)=>v).filter(v=>!iso[v]);
   const allPartitions=partitions(support);
   const localPatterns=new Map();
   for(const partition of allPartitions){
     const local=partition.map(h=>h&63).sort((a,b)=>a-b),key=local.join(",");
     if(!localPatterns.has(key))localPatterns.set(key,{local,count:0});
     localPatterns.get(key).count++;
   }
   const kept=[];
   let acceptedPartitions=0;
   for(const rep of item.representatives){
     const rows=rep.split(",").map(Number);
     const pIn=rows.map((row,v)=>{
       let sum=0;for(let u=0;u<6;u++)if(rows[u]>>v&1)sum+=d[u]-1;
       return ((iso[v]?24:22)-d[v]*(d[v]-1)/2-sum)/4;
     });
     const limits=pairs.map(([u,v])=>{
       let base=(rows[u]>>v&1)*(d[u]-1)+(rows[v]>>u&1)*(d[v]-1);
       for(let z=0;z<6;z++)if((rows[z]>>u&1)&&(rows[z]>>v&1))base++;
       return [base+Math.max(0,pIn[u]+pIn[v]-6),base+Math.min(pIn[u],pIn[v])];
     });
     if(limits.some(([minimum])=>minimum>10))continue;
     const fork=triples.filter(t=>t.some(u=>t.every(v=>v===u||(rows[u]>>v&1)))).map(t=>t.reduce((m,u)=>m|1<<u,0));
     const forkSet=new Set(fork);
     const deficient=quads.map(q=>q.reduce((m,u)=>m|1<<u,0)).filter(q=>!fork.some(f=>(f&q)===f));
     const valid=[];
     for(const pattern of localPatterns.values()){
       const h=pattern.local;
       if(h.some(mask=>pop(mask)===3&&forkSet.has(mask)))continue;
       if(deficient.some(mask=>!h.some(hole=>pop(hole)===3&&(hole&mask)===hole)))continue;
       let pass=true;
       for(let j=0;j<pairs.length;j++){
         const [u,v]=pairs[j],bits=(1<<u)|(1<<v),inHole=h.some(hole=>(hole&bits)===bits);
         const [minimum,maximum]=limits[j];
         if(maximum<(inHole?2:4)||minimum>(inHole?9:10)){pass=false;break;}
       }
       if(pass){valid.push(pattern.local);acceptedPartitions+=pattern.count;}
     }
     if(valid.length)kept.push({rows,patterns:valid});
   }
   result.push({isolates:item.isolates,roster:kept,raw_partitions:allPartitions.length,local_patterns:localPatterns.size,accepted_partitions:acceptedPartitions});
 }
 return result;
}
module.exports=filterDegreeSkeletonsA;
