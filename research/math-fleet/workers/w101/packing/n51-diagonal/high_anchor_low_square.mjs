// Cover every label above a threshold with genuine, disjoint whole squares.
// Enumerate the remaining low-label inventory only when its exact area is a
// square. The fixed choice of a pivot high label avoids duplicate orderings.
export function highAnchoredSquares(archive,n,threshold,maxNodes,maxCandidates=10000,lowCount=12,highCount=26,beginRoot=0,endRoot=Infinity,keepComplements=false,deferredHigh=0n) {
  if(n<=threshold||threshold<1||threshold>63||n>126)throw Error("Unsupported prefix range");
  const {words,size,value}=archive.columns(n), [a,b,c,d]=words;
  const target=(1n<<BigInt(n))-1n, low=(1n<<BigInt(threshold))-1n;
  if(typeof deferredHigh!=="bigint"||deferredHigh<0n||(deferredHigh&~(target^low))||deferredHigh===(target^low))throw Error("Deferred labels must be a proper subset of high labels");
  const high=(target^low)^deferredHigh, col=new Map();
  const forbidden=words.map((_,j)=>Number((deferredHigh>>BigInt(32*j))&4294967295n));
  for(let j=threshold;j<n;j++)if(high&(1n<<BigInt(j)))col.set(j,[]);
  for(let i=0;i<size;i++){
    if((a[i]&forbidden[0])||(b[i]&forbidden[1])||(c[i]&forbidden[2])||(d[i]&forbidden[3]))continue;
    for(const [j,rows] of col)if(words[j>>>5][i]&(1<<(j%32)))rows.push(i);
  }
  const rank=[...col.keys()].sort((x,y)=>col.get(x).length-col.get(y).length);
  const roots=col.get(rank[0]), candidates=new Map(), complements=new Map(),path=[],full=[];
  let nodes=0,highCovers=0,checks=0,capped=false,lastComplete=beginRoot-1;
  const limbArea=Array.from({length:Math.ceil(n/16)},()=>new Uint32Array(65536)), pop=new Uint8Array(65536);
  for(let i=1;i<65536;i++){
    const bit=i&-i,position=31-Math.clz32(bit);pop[i]=1+pop[i^bit];
    for(let l=0;l<limbArea.length;l++){const k=16*l+position+1;limbArea[l][i]=limbArea[l][i^bit]+k*(k+1);}
  }
  function consider(remaining) {
    highCovers++;
    if(keepComplements&&!complements.has(remaining))complements.set(remaining,path.map(i=>value(i).toString(16)));
    if(!remaining){if(path.length>=2)full.push(path.map(i=>value(i).toString(16)));return;}
    let count=0,area=0,bits=remaining,l=0;
    while(bits){const part=Number(bits&65535n);count+=pop[part];area+=limbArea[l++][part];bits>>=16n;}
    if(count<lowCount||count>highCount)return;
    const side=Math.sqrt(area);
    if(!Number.isInteger(side)||side%2!==0||remaining.toString(2).length>=side)return;
    const need=remaining.toString(16);
    if(!candidates.has(need))candidates.set(need,{n,known:path.map(i=>value(i).toString(16)),side,need,count});
    if(candidates.size>=maxCandidates)capped=true;
  }
  function recurse(remaining,used0,used1,used2,used3){
    if(++nodes>maxNodes){capped=true;return;}
    if(!(remaining&high)){consider(remaining);return;}
    let best=null,examined=0;
    for(const j of rank){
      if(!(remaining&(1n<<BigInt(j))))continue;
      const options=[];
      for(const i of col.get(j)){
        checks++;
        if((a[i]&used0)||(b[i]&used1)||(c[i]&used2)||(d[i]&used3))continue;
        options.push(i);if(best&&options.length>=best.length)break;
      }
      if(!options.length)return;
      if(!best||options.length<best.length)best=options;
      if(best.length===1||++examined===3)break;
    }
    for(const i of best){
      path.push(i);recurse(remaining^value(i),used0|a[i],used1|b[i],used2|c[i],used3|d[i]);path.pop();
      if(capped||full.length)return;
    }
  }
  const limit=Math.min(roots.length,endRoot);
  for(let root=beginRoot;root<limit;root++){
    const i=roots[root];path.push(i);recurse(target^value(i),a[i],b[i],c[i],d[i]);path.pop();
    if(capped||full.length)break;
    lastComplete=root;
  }
  return {n,threshold,deferredHigh:deferredHigh.toString(16),beginRoot,endRoot:limit,roots:roots.length,lastComplete,nodes,highCovers,checks,
    status:full.length?"WITNESS":capped?"PARTIAL":"EXHAUSTED_RANGE",full,candidates:[...candidates.values()],...(keepComplements?{complements:[...complements].map(([m,known])=>[m.toString(16),known])}:{})};
}
