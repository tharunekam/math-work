function shapeOf(key,size) {
 const rows=Array(size).fill(0),degrees=Array(size).fill(0),atLeast=Array(22).fill(0);
 let edges=0,position=0;
 for(let j=1;j<size;j++) for(let i=0;i<j;i++,position++) if(key&(1n<<BigInt(position))){
  rows[i]|=1<<j;rows[j]|=1<<i;degrees[i]++;degrees[j]++;edges++;
 }
 for(let i=0;i<size;i++)for(let d=0;d<=degrees[i];d++)atLeast[d]|=1<<i;
 return {rows,degrees,edges,atLeast,sortedDegree:[...degrees].sort((a,b)=>b-a)};
}

function findPositiveImage(pattern,host,limit,stats) {
 const m=pattern.rows.length,n=host.rows.length;
 if(m>n||pattern.edges>host.edges||pattern.sortedDegree.some((d,i)=>d>host.sortedDegree[i]))return null;
 function count(value){value-=value>>>1&0x55555555;value=(value&0x33333333)+(value>>>2&0x33333333);return ((value+(value>>>4)&0x0f0f0f0f)*0x01010101)>>>24;}
 let steps=0;
 for(const swap of [0,1]){
  if(pattern.degrees[0]>host.degrees[swap]||pattern.degrees[1]>host.degrees[1-swap])continue;
  if((pattern.rows[0]&2)&&!(host.rows[0]&2))continue;
  const domain=Array(m),image=new Int8Array(m).fill(-1);
  let valid=true;
  for(let i=2;i<m;i++){
   const row=pattern.rows[i];let possible=host.atLeast[pattern.degrees[i]]&~3;
   if(row&1)possible&=host.rows[swap];
   if(row&2)possible&=host.rows[1-swap];
   if(!possible){valid=false;break;}
   domain[i]=possible;
  }
  if(!valid)continue;
  image[0]=swap;image[1]=1-swap;
  function assign(used,remaining){
   if(!remaining)return true;
   if(++steps>limit)return false;
   let best=-1,mask=0,min=23,rank=0,undone=remaining;
   while(undone){
    const bit=undone&-undone;undone^=bit;
    const i=31-Math.clz32(bit),candidates=domain[i]&~used,amount=count(candidates);
    if(!amount)return false;
    if(amount<min||(amount===min&&pattern.degrees[i]>rank)){
     min=amount;mask=candidates;best=i;rank=pattern.degrees[i];
    }
   }
   const rest=remaining^(1<<best);
   while(mask&&steps<=limit){
    const b=mask&-mask;mask^=b;const v=31-Math.clz32(b),undo=[];
    let near=pattern.rows[best]&rest,ok=true;
    while(near){
     const x=near&-near;near^=x;const j=31-Math.clz32(x);
     const old=domain[j],next=old&host.rows[v];
     if(!(next&~used&~b)){ok=false;break;}
     if(next!==old){undo.push([j,old]);domain[j]=next;}
    }
    image[best]=v;
    if(ok&&assign(used|b,rest))return true;
    image[best]=-1;
    for(const [j,old]of undo)domain[j]=old;
   }
   return false;
  }
  if(assign(3,((1<<m)-1)&~3)){stats.searchNodes+=steps;return [...image];}
 }
 stats.searchNodes+=steps;
 if(steps>limit)stats.exhausted++;
 return null;
}

async function originalTrace(source,reader){
 const n=115300,keys=new Array(n),sizes=new Uint8Array(n),actions=new Uint8Array(n),ends=new Uint32Array(n),previous=new Int32Array(n).fill(-1),images=new Map();
 const rowMask=Array.from({length:21},(_,i)=>(1n<<BigInt(i))-1n),shift=Array.from({length:21},(_,i)=>BigInt(i*(i-1)/2));
 const callback={
  start(id,graph){
   let key=0n;
   for(let i=1;i<graph.length;i++)key|=(BigInt(graph[i])&rowMask[i])<<shift[i];
   sizes[id]=graph.length;keys[id]=key;
  },
  copy(id,earlier,image){previous[id]=earlier;images.set(id,image);},
  end(id,end,graph,action){ends[id]=end;actions[id]=action;}
 };
 const r=await reader(source,[0,0],callback,false);
 if(r.report.nodes!==n||r.report.finalOffset!=="126772663926696547")throw Error("original traversal or cursor differs");
 return {n,keys,sizes,actions,ends,previous,images};
}

function selectSubgraphs(data,options) {
 const {n,keys,sizes,actions,ends,previous,images}=data;
 const oldToNew=new Int32Array(n).fill(-1),rep=new Int32Array(n).fill(-1),transport=new Map(),kept=[],refs=new Map(),table=new Map(),library=[],patterns=new Map(),intervals=[];
 const stats={searchNodes:0,exhausted:0,attempts:0,subgraphMatches:0,identityMatches:0,originalCopies:0,originalSkipped:0};
 function direct(key,size){
  const same=table.get(key);
  if(same!==undefined&&sizes[same]<=size)return same;
  let bits=key;
  while(bits){const bit=bits&-bits;bits^=bit;const i=table.get(key^bit);if(i!==undefined&&sizes[i]<=size)return i;}
  return null;
 }
 function quote(id,old,map){
  const now=oldToNew[id],earlier=oldToNew[old],sm=sizes[old],lg=sizes[id];
  if(earlier<0||earlier>=now)throw Error("reference outside processed prefix");
  const image=map??Array.from({length:lg},(_,i)=>i);
  if(new Set(image.slice(0,sm)).size!==sm||image.slice(0,sm).some(i=>i>=lg)||image[0]+image[1]!==1)throw Error("invalid marked injection");
  let included=0n;
  for(let j=1;j<sm;j++)for(let i=0;i<j;i++)if(keys[old]&(1n<<BigInt(j*(j-1)/2+i))){
   const a=Math.min(image[i],image[j]),b=Math.max(image[i],image[j]);
   included|=1n<<BigInt(b*(b-1)/2+a);
  }
  if((keys[id]&included)!==included)throw Error("positive edge was lost under composed injection");
  refs.set(now,{previous:earlier,image,small:sm,large:lg});rep[id]=old;
  if(map)transport.set(id,image);
 }
 function visit(id){
  oldToNew[id]=kept.length;kept.push(id);
  if(previous[id]>=0){
   const prior=previous[id],old=rep[prior],im=images.get(id),map=transport.get(prior);
   if(old<0)throw Error("missing completed prior source");
   const composed=map?map.slice(0,sizes[old]).map(v=>im[v]):im.slice(0,sizes[old]);
   quote(id,old,composed);stats.originalCopies++;return;
  }
  const width=ends[id]-id;let old=width>=options.identityMinimum?direct(keys[id],sizes[id]):null,map=null;
  if(old!==null)stats.identityMatches++;
  if(old===null&&width>=options.cutMinimum&&library.length){
   const host=shapeOf(keys[id],sizes[id]);
   for(let k=0;k<Math.min(options.probes,library.length);k++){
    const small=library[k];stats.attempts++;
    const im=findPositiveImage(patterns.get(small),host,options.fuel,stats);
    if(im){old=small;map=im;stats.subgraphMatches++;break;}
   }
  }
  if(old!==null){
   quote(id,old,map);stats.originalSkipped+=width-1;
   for(let j=id+1;j<ends[id];j++){rep[j]=old;if(map)transport.set(j,map);}
   intervals.push([id,ends[id],old]);return;
  }
  rep[id]=id;
  let child=id+1;
  while(child<ends[id]){visit(child);child=ends[child];}
  if(child!==ends[id])throw Error("noncontiguous input subtree");
  if(sizes[id]<=options.patternMaximum&&width>1&&(library.length<options.probes||sizes[id]<=sizes[library.at(-1)])){
   const entry=shapeOf(keys[id],sizes[id]);
   const dominated = library.some(other=>findPositiveImage(patterns.get(other),entry,70,stats));
   if(!dominated){
    for(let j=library.length-1;j>=0;j--){
     const other=library[j];
     if(sizes[id]<=sizes[other]&&findPositiveImage(entry,patterns.get(other),70,stats)){
      library.splice(j,1);patterns.delete(other);
     }
    }
    patterns.set(id,entry);
    let low=0,high=library.length;
    const less=(x,y)=>sizes[x]-sizes[y]||patterns.get(x).edges-patterns.get(y).edges||x-y;
    while(low<high){const mid=(low+high)>>>1;if(less(library[mid],id)<=0)low=mid+1;else high=mid;}
    if(low<options.probes){library.splice(low,0,id);if(library.length>options.probes)patterns.delete(library.pop());}else{patterns.delete(id);}
   }

  }
  if(!table.has(keys[id])||sizes[id]<sizes[table.get(keys[id])])table.set(keys[id],id);
 }
 visit(0);return {kept,refs,intervals,stats};
}

export {shapeOf, originalTrace, selectSubgraphs};
