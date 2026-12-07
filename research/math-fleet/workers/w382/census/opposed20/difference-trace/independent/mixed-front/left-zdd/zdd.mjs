
export function buildLeftZDD(manifest,read){
 const words=new Float64Array(manifest.masks),ids=new Uint32Array(manifest.masks).fill(1);
 let count=0;
 for(let p=0;p<manifest.chunks.length;p++){const part=manifest.chunks[p],bytes=read(p);let previous=part.prior,gap=0,m=1;
  for(const b of bytes){gap+=(b&127)*m;if(b&128){m*=128;continue;}if(!gap)throw Error('nonpositive gap');
   previous+=gap;words[count++]=previous;gap=0;m=1;}
  if(count!==part.stop||previous!==part.last||m!==1)throw Error('left census boundary');}
 const levels=[];let next=2;
 for(let bit=0;bit<45;bit++){const unique=new Map(),pairs=[];let n=0,unaries=0;
  for(let j=0;j<count;){const w=words[j],parent=Math.floor(w/2);let low=0,high=0;
   if(w%2===0){low=ids[j++];if(j<count&&words[j]===w+1)high=ids[j++];}else high=ids[j++];
   let id=low;if(high){const k=low*67108864+high;id=unique.get(k);
    if(id===undefined){id=next++;if(next>=67108864)throw Error('pair key width');unique.set(k,id);pairs.push(low,high);}
   }else unaries++;
   words[n]=parent;ids[n++]=id;
  }
  levels.push({bit,prefixes:count,parents:n,nodes:unique.size,zero_suppressions:unaries,pairs});
  count=n;
 }
 if(count!==1||words[0]!==0)throw Error('root');
 return {root:ids[0],nodes:next-2,levels};
}


export function unpackZDD(manifest,readLevel){
 const low=new Uint32Array(manifest.nodes+2),high=low.slice(),level=new Int8Array(manifest.nodes+2).fill(-1),weights=new Uint8Array(manifest.nodes+2),counts=new Float64Array(manifest.nodes+2);counts[1]=1;let id=2;
 for(const p of manifest.levels){const bytes=readLevel(p.bit);let i=0;
  function nat(){let x=0,b=1;for(;;){if(i>=bytes.length)throw Error('truncated child');const q=bytes[i++];x+=(q&127)*b;if(q<128)return x;b*=128;if(b>2**27)throw Error('child overflow');}}
  const first=id,unique=new Set();
  for(let j=0;j<p.nodes;j++){const l=nat(),h=nat(),key=l*67108864+h;
   if(!h||l>=first||h>=first||unique.has(key))throw Error('nonreduced layer');unique.add(key);
   if(l&&weights[l]!==weights[h]+1)throw Error('inhomogeneous represented family');
   low[id]=l;high[id]=h;level[id]=p.bit;counts[id]=counts[l]+counts[h];weights[id]=weights[h]+1;id++;}
  if(i!==bytes.length)throw Error('extra child data');
 }
 if(id!==manifest.nodes+2||manifest.root!==id-1)throw Error('missing root');
 function accepts(word){let n=manifest.root,left=word;
  while(n>1){const b=2**level[n];if(left>=2*b)return false;if(left>=b){left-=b;n=high[n];}else n=low[n];}
  return n===1&&left===0;}
 return {low,high,level,counts,weights,accepts};
}
export function verifyLeftZDD(tree,population,readChunk){
 const {low,high,level,counts,weights,accepts}=tree,root=low.length-1;
 if(weights[root]!==21||counts[root]!==population.masks)throw Error('incorrect weight or family size');
 const reached=new Uint8Array(low.length);reached[root]=1;
 for(let x=root;x>=2;x--)if(reached[x]){reached[low[x]]=1;reached[high[x]]=1;}
 let reachable=0;for(let x=2;x<low.length;x++)reachable+=reached[x];if(reachable!==low.length-2)throw Error('unreachable nodes');
 let n=0;
 for(let i=0;i<population.chunks.length;i++){const part=population.chunks[i];let word=part.prior,z=0,m=1;
  for(const b of readChunk(i)){z+=(b&127)*m;if(b&128){m*=128;continue;}if(!z)throw Error('zero census gap');word+=z;z=0;m=1;if(!accepts(word))throw Error('lost physical census word');n++;}
  if(n!==part.stop||word!==part.last||m!==1)throw Error('input boundary');}
 return {nodes:low.length-2,reachable,root,weight:weights[root],exact_size:counts[root],distinct_source_words_accepted:n};
}
