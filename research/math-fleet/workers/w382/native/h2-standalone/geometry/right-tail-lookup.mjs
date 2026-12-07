/** Exact bitset feasibility for a free 45-site right selection under any supplied 22-site availability family. */
function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0xf0f0f0f)*0x1010101)>>>24;}
export function independentlyPossible(nearMasks,goal=19){
 if(goal!==19&&goal!==20)throw Error("Expected a target of 19 or 20");
 const least=goal-14;
 const tails=Array.from({length:24},()=>[]), goodU=new Uint8Array(1<<22);
 function safe(i,n){for(let d=1;3*d<n;d++)if((i & (i>>d) & (i>>(2*d)) & (i>>(3*d)))!==0)return false;return true;}
 for(let y=0;y<1<<23;y++)if(safe(y,23))tails[pop(y)].push(y);
 const crossings=[];for(let start=0;start<22;start++)for(let step=1;start+3*step<45;step++){if(start+3*step<22)continue;let u=0,v=0;for(let k=0;k<4;k++){const j=start+k*step;if(j<22)u|=1<<j;else v|=1<<(j-22);}crossings.push([u,v]);}
 function filters(k){
  const pool=tails[goal-k]??[],sets=new Map(),blocks=Math.ceil(pool.length/32);
  function avoids(mask){if(sets.has(mask))return sets.get(mask);const bits=new Uint32Array(blocks);for(let j=0;j<pool.length;j++)if((pool[j]&mask)!==mask)bits[j>>5]|=1<<(j&31);sets.set(mask,bits);return bits;}
  function extendsNear(A){if(!safe(A,22))return false;const forbidden=new Set();for(const [u,v] of crossings)if((u&A)===u)forbidden.add(v);
   if(!forbidden.size)return pool.length>0;const ordered=[...forbidden].sort((a,b)=>pop(a)-pop(b)),slices=ordered.map(avoids);
   for(let off=0;off<blocks;off++){let possible=slices[0][off];for(let i=1;possible&&i<slices.length;i++)possible&=slices[i][off];if(possible)return true;}return false;
  }return extendsNear;
 }
 const actual=new Set(nearMasks),requires=new Set(actual);
 for(const m of nearMasks){let sub=m;while(sub){if(pop(sub)>=least)requires.add(sub);sub=(sub-1)&m;}}
 const groups=Array.from({length:23},()=>[]);for(const a of requires)groups[pop(a)].push(a);
 const totals={};for(let k=least;k<groups.length;k++){if(!groups[k].length)continue;const extensions=filters(k);let inherited=0,computed=0,local=0;for(const A of groups[k]){
  let v=A,yes=false;while(v){const b=v&-v;v^=b;if(goodU[A^b]){yes=true;inherited++;break;}}
  if(!yes){computed++;yes=extensions(A);if(yes)local++;}if(yes)goodU[A]=1;
 }totals[k]={group:groups[k].length,inherited,computed,local};}
 return {lookup:goodU,stars:totals};
}
