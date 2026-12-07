"use strict";

// A K4-free ordinary 3-graph is stored by its vertex-mask triples.
function pop(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}
function masks(n, k) {
  return Array.from({length: 1 << n}, (_, m) => m).filter(m => pop(m) === k);
}
function decideExactOldHoles(n,parents,target,hmax,oldTarget) {
 const pair=masks(n,2), full=(1<<n)-1, limb=p=>pair.indexOf(p);
 const remaining=Array.from({length:1<<n},(_,bits)=>{
  let a=0,b=0;pair.forEach((p,i)=>{if((p&bits)===p) {if(i<26)a|=1<<i;else b|=1<<(i-26)}});return [a,b];
 });
 const allLo=remaining[full][0],allHi=remaining[full][1];
 let stats={parents:0,assignments:0,choices:0,maximalLinks:0};
 for(const old of parents){
  stats.parents++;const targetLink=target-old.length, missing=n*(n-1)*(n-2)/6-old.length;
  const triples=old.map(t=>remaining[t]);
  const vertexPairs=Array.from({length:n},(_,v)=>[allLo^remaining[full^(1<<v)][0],allHi^remaining[full^(1<<v)][1]]);
  const domain=Array.from({length:n},(_,v)=>{
   let conflicts=old.filter(t=>t&(1<<v)).map(t=>t^(1<<v));
   return Array.from({length:1<<n},(_,m)=>m).filter(m=>!(m&(1<<v))&&conflicts.every(p=>(p&m)!==p))
    .map(m=>[m,pop(m)*(pop(m)-1)/2]).sort((a,b)=>b[1]-a[1]);
  });
  const rows=[];let witness=null;
  function attach(oldH) {
   stats.assignments++;
   const lo=new Uint32Array(1<<n),hi=new Uint32Array(1<<n),degrees=new Uint16Array(1<<n);
   for(let k=1;k<=full;k++){
    const b=k&-k,i=31-Math.clz32(b),a=remaining[rows[i]|b];
    lo[k]=lo[k^b]|(a[0]&vertexPairs[i][0]);hi[k]=hi[k^b]|(a[1]&vertexPairs[i][1]);
    degrees[k]=degrees[k^b]+pop(rows[i]);
   }
   let cached=new Map();
   for(let out=0;out<=full;out++){
    const left=full^out, star=pop(out)*(pop(out)-1)/2, ol=remaining[out][0],oh=remaining[out][1];
    for(let inc=left;;inc=(inc-1)&left){
     const holes=pair.length-star-degrees[inc]-targetLink;
     if(holes>=0&&holes<=hmax-oldH){
      stats.choices++;
      const a=allLo&~(ol|lo[inc]),b=allHi&~(oh|hi[inc]),key=a+(b*67108864);
      if(!cached.has(key)){
       cached.set(key,true);stats.maximalLinks++;
       const cliques=triples.filter(([x,y])=>(x&a)===x&&(y&b)===y);
       function hit(x,y,k){
        const q=cliques.find(([aa,bb])=>!(aa&x)&&!(bb&y));
        if(!q)return [x,y];
        if(k===0)return null;
        for(let bits=q[0];bits;bits&=bits-1){let z=hit(x|(bits&-bits),y,k-1);if(z)return z;}
        for(let bits=q[1];bits;bits&=bits-1){let z=hit(x,y|(bits&-bits),k-1);if(z)return z;}
        return null;
       }
       const killed=hit(0,0,holes);
       if(killed){
        let [u,v]=killed;
        for(let i=0;pop(u)+pop(v)<holes&&i<pair.length;i++){
         if(i<26){if(a&(1<<i))u|=1<<i;}else if(b&(1<<(i-26)))v|=1<<(i-26);
        }
        const chosen=pair.filter((p,i)=>i<26 ? ((a&~u)&(1<<i)) : ((b&~v)&(1<<(i-26))));
        witness={parent:old,child:old.concat(chosen.map(p=>p|(1<<n))), rows:rows.map((r,i)=>inc&(1<<i)?r|(1<<n):r).concat([out]),oldH,newH:holes};
        return true;
       }
      }
     }
     if(inc===0)break;
    }
   }
   return false;
  }
  function assign(v,F){
   if(v===n)return F===missing-oldTarget&&attach(missing-F);
   let max=F,own=null;
   for(let i=v;i<n;i++){let forbidden=0;for(let j=0;j<v;j++)if(rows[j]&(1<<i))forbidden|=1<<j;
    const d=domain[i].filter(([m])=>!(m&forbidden));max+=d[0][1];if(i===v)own=d;}
   if(max<missing-oldTarget)return false;
   for(const [m,f] of own){rows[v]=m;if(assign(v+1,F+f))return true;}return false;
  }
  if(assign(0,0))return {stats,witness};
 }
 return {stats,witness:null};
}

module.exports={decideExactOldHoles};
