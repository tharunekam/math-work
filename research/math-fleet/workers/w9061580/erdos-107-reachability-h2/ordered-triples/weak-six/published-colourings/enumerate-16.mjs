function forbiddenSubsets(n,table,literalBad){
 const T=Array.from({length:n},()=>Array.from({length:n},()=>new Uint8Array(n)));let p=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)T[a][b][c]=+table[p++];
 if(p!==table.length)throw Error('wrong source size');
 const split=n>>1,left=[],right=[],cross=new Map,small=new Set,bySize={};
 for(const k of [5,6]){
  const bad=literalBad(k),xs=Array(k);let examined=0,minimal=0;
  function visit(d,lo,word,l,r){
   if(d<k){for(let i=lo;i<=n-(k-d);i++){xs[d]=i;visit(d+1,i+1,word+2**i,l|(i<split?1<<i:0),r|(i<split?0:1<<(i-split)))}return}
   if(k===6&&xs.some(i=>small.has(word-2**i)))return;
   let code=0,j=0;for(let a=0;a<k;a++)for(let b=a+1;b<k;b++)for(let c=b+1;c<k;c++)code|=T[xs[a]][xs[b]][xs[c]]<<j++;
   examined++;if(!bad[code])return;minimal++;if(k===5)small.add(word);
   if(!l)right.push(r);else if(!r)left.push(l);else{let s=cross.get(l);if(!s)cross.set(l,s=[]);s.push(r)}
  }
  visit(0,0,0,0,0);bySize[k]={examined,minimal};
 }
 function feasible(m,obstructions){
  const bad=new Uint8Array(1<<m),pop=new Uint8Array(1<<m);for(const b of obstructions)bad[b]=1;
  for(let i=0;i<m;i++){const bit=1<<i;for(let word=0;word<bad.length;word++)if((word&bit)&&bad[word^bit])bad[word]=1}
  const list=[];for(let word=0;word<bad.length;word++){if(word)pop[word]=pop[word&(word-1)]+1;if(!bad[word])list.push(word)}
  return {list,pop};
 }
 return {split,bySize,left,right,cross,validL:feasible(split,left),validR:feasible(n-split,right)};
}
function inducedCensus(n,table,cut,literalBad,weakCount){
 const {split,bySize,cross,validL,validR}=forbiddenSubsets(n,table,literalBad);
 const left=validL.list,right=validR.list.sort((a,b)=>validR.pop[b]-validR.pop[a]),maxR=validR.pop[right[0]],maxL=Math.max(...left.map(l=>validL.pop[l])),rightRows=right.filter(r=>validR.pop[r]>=cut-maxL);
 const groups=Array.from(cross.entries()),rightMasks=[...new Set(groups.flatMap(g=>g[1]))],chunks=Math.ceil(rightRows.length/32),projections=new Map;
 for(const m of rightMasks){const bitmap=new Uint32Array(chunks);for(let j=0;j<rightRows.length;j++)if((rightRows[j]&m)===m)bitmap[j>>5]|=1<<(j&31);projections.set(m,bitmap)}
 const threshold=Array.from({length:n+2},(_,k)=>rightRows.filter(r=>validR.pop[r]>=k).length);const counts=Array(n+1).fill(0),example=Array(n+1).fill(null);let joined=0;const allAt16=[];
 for(const l of left){
  const len=validL.pop[l],need=Math.max(0,cut-len);if(need>maxR)continue;const end=threshold[need];if(!end)continue;
  const masks=new Set;for(const [lm,rms]of groups)if((l&lm)===lm)for(const m of rms)masks.add(m);
  const sorted=[...masks].sort((a,b)=>validR.pop[a]-validR.pop[b]),minimal=[];
  for(const m of sorted)if(!minimal.some(k=>(k&m)===k))minimal.push(m);
  const bitmaps=minimal.map(m=>projections.get(m));
  for(let b=0;b<Math.ceil(end/32);b++){let valid=-1;for(const x of bitmaps){valid&=~x[b];if(!valid)break}
   while(valid){const i=32*b+31-Math.clz32(valid&-valid);valid&=valid-1;if(i>=end)continue;
    const r=rightRows[i],total=len+validR.pop[r];counts[total]++;joined++;if(total===16)allAt16.push(l+2**split*r);
    if(example[total]===null){const set=[];for(let v=0;v<n;v++)if(v<split?(l>>v&1):(r>>(v-split)&1))set.push(v);example[total]=set}
   }
  }
 }
 const index=new Map;let at=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)index.set([a,b,c].join(','),at++);
 const examples=[];for(const set of example)if(set){let t='';for(let a=0;a<set.length;a++)for(let b=a+1;b<set.length;b++)for(let c=b+1;c<set.length;c++)t+=table[index.get([set[a],set[b],set[c]].join(','))];const profile=weakCount(set.length,t);if(profile.some(Boolean))throw Error('literal witness failed');examples.push({labels:set,table:t})}
 return {n,cut,split,bySize,validLeft:left.length,validRight:right.length,counts:counts.slice(cut),joined,examples,allAt16};
}
export {inducedCensus};
