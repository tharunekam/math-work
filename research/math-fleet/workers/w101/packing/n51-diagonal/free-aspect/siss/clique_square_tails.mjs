// Search for one small, square-area remainder after choosing disjoint known
// squares. Bitset intersections enumerate cliques of compatible boards,
// including nonmaximal cliques. Each clique is reached in index order.
export function cliqueSquareTails(index, compatible, first, maximum=96, maxTail=22, limit=2000000) {
  const anchor=BigInt("0x"+first),bound=1n<<BigInt(maximum);
  const getInfo=(m)=>{let count=0,area=0;for(let bits=m,k=1;bits;bits>>=1n,k++)if(bits&1n){count++;area+=k*(k+1);}
    return {m,count,area};};
  const root=getInfo(anchor),rows=[];
  for(let i=0;i<compatible.nrows;i++){const m=compatible.value(i);if(m>=bound)break;rows.push(getInfo(m));}
  const length=rows.length,words=Math.ceil(length/32);
  const parts=rows.map(r=>[0,32,64].map(n=>Number(r.m>>BigInt(n)&4294967295n)));
  const all=new Uint32Array(words).fill(0xffffffff);
  if(length%32)all[words-1]=2**(length%32)-1;
  const neighbors=new Array(length);
  function after(i){
    if(neighbors[i])return neighbors[i];
    const bits=new Uint32Array(words),a=parts[i];
    for(let j=i+1;j<length;j++){const b=parts[j];
      if(!(a[0]&b[0])&&!(a[1]&b[1])&&!(a[2]&b[2]))bits[j>>>5]|=1<<(j%32);
    }
    neighbors[i]=bits;return bits;
  }
  const stack=[],complete=[],seen=new Set(),prefix=Array.from({length:maximum+1},(_,n)=>(1n<<BigInt(n))-1n);
  let nodes=0,limited=false;
  function visit(used,count,area,choices,firstWord) {
    if(nodes>=limit){limited=true;return;}nodes++;
    const highest=used.toString(2).length;
    for(let n=Math.max(highest,count+2);n<=Math.min(maximum,count+maxTail);n++){
      if(n%4===1)continue;
      const square=Math.sqrt(n*(n+1)*(n+2)/3-area);if(!Number.isInteger(square)||square<=0||square%2)continue;
      const residue=prefix[n]^used;if(residue.toString(2).length>=square)continue;
      const h=residue.toString(16),key=n+'/'+h;if(seen.has(key))continue;seen.add(key);
      complete.push({n,side:square,remaining:h,remainingCount:n-count,anchor:first,
        otherBoards:stack.map(i=>rows[i].m.toString(16)),alreadyKnown:index.lookup(residue)!==undefined});
    }
    for(let w=firstWord;w<words;w++)for(let available=choices[w];available;available=(available^(available&-available))>>>0){
      const i=w*32+31-Math.clz32(available&-available),r=rows[i];
      if(count+r.count>maximum-2)continue;
      const keep=after(i),next=new Uint32Array(words);
      for(let j=w;j<words;j++)next[j]=choices[j]&keep[j];
      stack.push(i);visit(used|r.m,count+r.count,area+r.area,next,w);stack.pop();
      if(limited)return;
    }
  }
  visit(anchor,root.count,root.area,all,0);
  return {first,rows:length,nodes,limited,found:complete};
}
