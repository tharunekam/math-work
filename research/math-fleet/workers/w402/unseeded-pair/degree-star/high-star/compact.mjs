export function compactStream(root,tape,capOrder,verify,skipVerify,shapeOf,findImage,options){
 const n=tape.length,ends=new Uint32Array(n);
 const original=verify(root,tape,capOrder,false,{end(pos,stop){ends[pos]=stop;}});
 if(ends[0]!==n)throw Error("unindexed root");
 const keys=[],sizes=[],actions=[],refs=new Map(),open=new Map(),table=new Map(),library=[],patterns=new Map(),ord=[],look = Array.from({length:22},(_,i)=>(1n<<BigInt(i))-1n),shift=Array.from({length:22},(_,i)=>BigInt(i*(i-1)/2));
 const stats={searchNodes:0,exhausted:0,attempts:0,proper:0,identical:0,nearHigh:0,skipped:0,completed:0,peakLibrary:0};
 function shapeDirect(rows){const degrees=[],atLeast=Array(22).fill(0);let sum=0;for(let v=0;v<rows.length;v++){let r=rows[v],d=0;while(r){r&=r-1;d++;}degrees.push(d);sum+=d;for(let j=0;j<=d;j++)atLeast[j]|=1<<v;}return{rows,degrees,atLeast,edges:sum/2,sortedDegree:[...degrees].sort((a,b)=>b-a)};}
 function keyOf(g){let k=0n;for(let j=1;j<g.length;j++)k|=(BigInt(g[j])&look[j])<<shift[j];return k;}
 function before(pos,g){
  const i=keys.length, key=keyOf(g),current=shapeDirect(g),size=g.length,width=ends[pos]-pos;
  keys.push(key);sizes.push(size);actions.push(tape[pos]);ord.push(pos);
  if(((g[0]|g[1])&current.atLeast[4])!==0){actions[i]=23;stats.nearHigh++;stats.skipped+=width-1;return ends[pos];}
  if(tape[pos]===22 ||width<options.minimum){open.set(pos,{i,key,current,width});return undefined;}
  let old=table.get(key),image=null;
  if(old!==undefined&&sizes[old]<=size){image=Array.from({length:size},(_,j)=>j);stats.identical++;}
  else for(const k of library){stats.attempts++;const m=findImage(patterns.get(k),current,options.fuel,stats);if(m){old=k;image=m;stats.proper++;break;}}
  if(image){
    if(old>=i||new Set(image.slice(0,sizes[old])).size!==sizes[old]||image[0]+image[1]!==1)throw Error('invalid stored graph injection');
    const small=patterns.get(old)??shapeOf(keys[old],sizes[old]);
    for(let u=0;u<small.rows.length;u++)for(let v=0;v<u;v++)if((small.rows[u]&(1<<v))&&!(g[image[u]]&(1<<image[v])))throw Error('copied edge missing');
    refs.set(i,{previous:old,image,small:sizes[old],large:size});stats.skipped+=width-1;return ends[pos];
  }
  open.set(pos,{i,key,current,width});return undefined;
 }
 function after(pos,end,act){
   const entry=open.get(pos);if(!entry)throw Error('open board absent');open.delete(pos);
   const {i,key,current,width}=entry;actions[i]=act;stats.completed++;
   if(!table.has(key)||sizes[i]<sizes[table.get(key)])table.set(key,i);
   if(width<=1||sizes[i]>options.maxSize||(library.length>=options.probes&&sizes[i]>sizes[library.at(-1)]))return;
   if(library.some(other=>findImage(patterns.get(other),current,70,stats)))return;
   for(let j=library.length-1;j>=0;j--){const other=library[j];if(sizes[i]<=sizes[other]&&findImage(current,patterns.get(other),70,stats)){library.splice(j,1);patterns.delete(other);}}
   patterns.set(i,current);let a=0,b=library.length;while(a<b){const m=(a+b)>>>1,other=library[m];
     if(sizes[other]<sizes[i]||(sizes[other]===sizes[i]&&(patterns.get(other).edges<current.edges||(patterns.get(other).edges===current.edges&&other<i))))a=m+1;else b=m;}
   if(a<options.probes){library.splice(a,0,i);if(library.length>options.probes)patterns.delete(library.pop());}else patterns.delete(i);
   stats.peakLibrary=Math.max(stats.peakLibrary,library.length);
 }
 skipVerify(root,tape,capOrder,false,{skip:before,end:after});
 if(keys.length+stats.skipped!==n||open.size||actions.length!==keys.length)throw Error('subtrees do not partition the original certificate');
 return {trace:{n:keys.length,keys,sizes,actions},selected:{kept:keys.map((_,i)=>i),refs},stats,original};
}
