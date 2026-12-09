'use strict';
// If an s-subset must realize some color from T, every such subset must
// contain an edge whose domain meets T. A unique possible edge is forced.
function paletteWitnesses(n,rankCount,requirements){
 if(n>20||rankCount>16)throw Error('bitset certificate bounds exceeded');
 const pop=v=>{let k=0;for(;v;v&=v-1)k++;return k;};
 const bits=Array.from({length:1<<n},(_,v)=>pop(v));
 const E=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)E.push([a,b]);
 const tests=[];for(const [sites,required] of requirements){if(sites>n)continue;
  for(let t=1;t<1<<rankCount;t++)if(pop(t)===1+rankCount-required)tests.push([t,sites]);}
 const all=(1<<n)-1;
 return function propagate(dom){
  let changed=false;
  for(const [T,k] of tests){
   const adj=new Uint32Array(n),ambiguous=[];
   for(let i=0;i<E.length;i++){const d=dom[i];if(!(d&T))continue;const [a,b]=E[i];
    adj[a]|=1<<b;adj[b]|=1<<a;if(d&~T)ambiguous.push(i);}
   function independent(v,h){
    if(h<=1)return h<=0||v!==0;if(bits[v]<h)return false;
    let pivot=0,max=0;
    for(let w=v;w;w&=w-1){const j=31-Math.clz32(w&-w),degree=bits[adj[j]&v];
     if(degree>max){pivot=j;max=degree;}}
    if(!max)return true;if(bits[v]===h)return false;
    const rest=v&~(1<<pivot);
    return (bits[v]-max>=h&&independent(rest&~adj[pivot],h-1))||independent(rest,h);
   }
   if(independent(all,k))return {ok:false,rule:'missing-colors-'+k};
   for(const i of ambiguous){const [a,b]=E[i],live=all&~(adj[a]|adj[b]|(1<<a)|(1<<b));
    if(independent(live,k-2)){const d=dom[i]&T;if(d!==dom[i]){dom[i]=d;changed=true;}}
   }
  }
  return {ok:true,changed};
 };
}
module.exports={paletteWitnesses};
