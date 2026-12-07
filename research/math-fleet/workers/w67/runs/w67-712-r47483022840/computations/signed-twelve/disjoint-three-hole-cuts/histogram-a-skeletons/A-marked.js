function enumerateMarkedSkeletonsA(cases){
 function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
 function partitions(remaining,holes,output){
   if(!remaining.length){output.push(holes);return;}
   const x=remaining[0];
   for(let a=1;a<remaining.length;a++)for(let b=a+1;b<remaining.length;b++){
     const mask=(1<<x)|(1<<remaining[a])|(1<<remaining[b]);
     partitions(remaining.filter(v=>!(mask>>v&1)),holes.concat(mask),output);
   }
 }
 const result=[];
 for(const item of cases){
   const [ic,iq,ip]=item.isolates,iso=Array(12).fill(false);
   for(let j=0;j<ic;j++)iso[j]=true;
   for(let j=0;j<iq;j++)iso[2+j]=true;
   for(let j=0;j<ip;j++)iso[6+j]=true;
   const support=Array.from({length:12},(_,v)=>v).filter(v=>!iso[v]),all=[];
   partitions(support,[],all);
   const normalized=new Map();
   for(const holes of all){
     const local=holes.map(mask=>mask&63).sort((a,b)=>a-b);
     const key=local.join(",");
     if(!normalized.has(key))normalized.set(key,new Map());
     const upper=6+ip;
     const parts=holes.map(mask=>({low:mask&63,high:(mask>>upper)}));
     const descriptor=parts.map(p=>[p.low,pop(p.high)]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
     const repKey=descriptor.map(p=>p.join(":")).join(",");
     const bucket=normalized.get(key);
     if(!bucket.has(repKey))bucket.set(repKey,holes);
   }
   const marked=[];
   for(const skeleton of item.roster)for(const pattern of skeleton.patterns)
     for(const holes of normalized.get(pattern.join(",")).values())marked.push({rows:skeleton.rows,holes});
   result.push({isolates:item.isolates,marked});
 }
 return result;
}
module.exports=enumerateMarkedSkeletonsA;
