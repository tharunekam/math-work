function independentRows(counts){
 const pc=new Uint8Array(4096);for(let m=0;m<4096;m++){let x=m;while(x){pc[m]++;x-=x&-x;}}
 const degrees=[];counts.forEach((num,d)=>{for(let i=0;i<num;i++)degrees.push(d);});
 const degreeMasks=counts.map((_,d)=>degrees.reduce((m,n,i)=>n===d?m|(1<<i):m,0));
 const sigIds=new Map(),rowsCache=new Map(),pairCache=new Map(),partialCache=new Map();
 function id(s){const key=s.d+";"+s.h+";"+s.input.join(",");if(!sigIds.has(key))sigIds.set(key,sigIds.size);return sigIds.get(key);}
 function masks(s,i){const k=id(s)+":"+i;if(rowsCache.has(k))return rowsCache.get(k);const options=[];
   for(let b=0;b<4096;b++)if(!(b&(1<<i))&&s.input.every((x,d)=>pc[b&degreeMasks[d]]===x))options.push(b);rowsCache.set(k,options);return options;
 }
 function achievable(s,t,rev){
   const key=id(s)+":"+id(t)+":"+rev;if(pairCache.has(key))return pairCache.get(key);
   const i=degrees.indexOf(s.d),j=degrees.findIndex((g,v)=>v!==i&&g===t.d);
   const b=masks(s,i).find(mask=>(mask>>j&1)===rev),codes=new Set();
   if(b!==undefined)for(const c of masks(t,j)){
     const out=c>>i&1;if(out&&rev)continue;
     // Directly count common predecessors. Their own degree plays no role.
     let f=0;for(let v=0;v<12;v++)if((b&(1<<v))&&(c&(1<<v)))f++;
     if(out)f+=s.d-1;if(rev)f+=t.d-1;
     for(let h=0;h<=Math.min(s.h,t.h);h++){const deficit=f+2*h-4;
       if(deficit<0||deficit>4||(s.h===2&&t.h===2&&h===0&&deficit===0))continue;
       codes.add(25*out+5*h+deficit);}
   }
   const result=Array.from(codes);pairCache.set(key,result);return result;
 }
 function extend(states,options,H,D){const next=new Set();
   for(const x of states)for(const y of options)if(x%5+y%5<=4&&Math.floor(x/5)%5+Math.floor(y/5)%5<=H&&Math.floor(x/25)+Math.floor(y/25)<=D)next.add(x+y);
   return next;
 }
 function group(s,others,degree){
   const key=id(s)+"/"+degree+"/"+others.map(id).sort((a,b)=>a-b).join(",");if(partialCache.has(key))return partialCache.get(key);
   const target=s.input[degree],H=2*s.h,D=s.d;let dp=Array.from({length:target+1},()=>new Set());dp[0].add(0);
   for(const t of others){const next=Array.from({length:target+1},()=>new Set());
     for(let got=0;got<=target;got++)for(let a=0;a<=1&&a+got<=target;a++)for(const z of extend(dp[got],achievable(s,t,a),H,D))next[got+a].add(z);
     dp=next;
   }
   const out=Array.from(dp[target]);partialCache.set(key,out);return out;
 }
 return function verify(rows){
   for(let i=11;i>=0;i--){const s=rows[i],H=2*s.h,D=s.d,parts=[];
     for(let d=1;d<=5;d++)if(counts[d]){const rest=rows.filter((t,j)=>j!==i&&t.d===d);const g=group(s,rest,d);if(!g.length)return false;parts.push(g);}
     parts.sort((a,b)=>a.length-b.length);let sums=new Set([0]);for(const g of parts){sums=extend(sums,g,H,D);if(!sums.size)return false;}
     if(!sums.has(25*D+5*H+4))return false;
   }return true;
 };
}
module.exports={independentRows};
