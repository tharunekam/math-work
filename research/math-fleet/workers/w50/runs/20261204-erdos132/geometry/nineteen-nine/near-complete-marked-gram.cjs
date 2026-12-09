'use strict';
const {gramSpan}=require('./marked-convex-gram-span.cjs');
function nearCompleteGram(n,maxSites=6){
 const edge=Array.from({length:n},()=>[]);
 let serial=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edge[a][b]=edge[b][a]=serial++;
 const cache=new Map();
 function check(word,size){
  const levels=[...new Set(word)].sort((a,b)=>a-b),key=word.map(v=>levels.indexOf(v)).join('');
  let ok=cache.get(key);
  if(ok===undefined){ok=gramSpan(word,size);if(cache.size<100000)cache.set(key,ok);}
  return ok;
 }
 return domains=>{
  let changed=false;
  function visit(s,start,open){
   if(s.length>=5){
    const indices=[];
    for(let a=0;a<s.length;a++)for(let b=a+1;b<s.length;b++)indices.push(edge[s[a]][s[b]]);
    const word=indices.map(e=>31-Math.clz32(domains[e]));
    if(open<0){if(!check(word,s.length))return false;}
    else{
     const position=indices.indexOf(open);let supported=0;
     for(let mask=domains[open];mask;mask&=mask-1){
      const bit=mask&-mask;word[position]=31-Math.clz32(bit);
      if(check(word,s.length))supported|=bit;
     }
     if(!supported)return false;
     if(supported!==domains[open]){domains[open]=supported;changed=true;}
    }
    if(s.length===maxSites)return true;
   }
   for(let v=start;v<n;v++){
    let missing=open,eligible=true;
    for(const u of s){
     const e=edge[u][v],mask=domains[e];
     if(!(mask&(mask-1)))continue;
     if(missing>=0){eligible=false;break;}
     missing=e;
    }
    if(eligible&&!visit([...s,v],v+1,missing))return false;
   }
   return true;
  }
  return visit([],0,-1)?{ok:true,changed}:{ok:false,rule:'near-complete-marked-Gram'};
 };
}
module.exports={nearCompleteGram};
