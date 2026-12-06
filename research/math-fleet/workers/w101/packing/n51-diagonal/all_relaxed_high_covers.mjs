// Cover all but a bounded number of upper labels by disjoint known squares.
// At the chosen pivot take exactly one compatible containing board, or mark
// the label deferred and remove all boards containing it. Different anchors
// may leave the same residue; keep one positive construction for each residue.
export function relaxedHighCovers(archive,n,threshold,budget) {
  if(!Number.isInteger(n)||!Number.isInteger(threshold)||threshold<32||threshold>=n||n>64||budget<0||!Number.isInteger(budget))throw Error("Unsupported packed range");
  const {size,words,value}=archive.columns(n),[lo,hi]=words,target=(1n<<BigInt(n))-1n;
  const required=Number((target^((1n<<BigInt(threshold))-1n))>>32n)>>>0;
  const rows=[],ranks=[],counts=new Uint32Array(32),paths=new Map(),trail=[];
  let nodes=0,intersections=0,visitedLeaves=0;
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;}
  for(let j=threshold-32;j<n-32;j++)ranks.push(j);
  for(let i=0;i<size;i++)if(hi[i]&required){rows.push(i);for(const j of ranks)if(hi[i]&(1<<j))counts[j]++;}
  ranks.sort((a,b)=>counts[a]-counts[b]);
  function visit(available,need,room,used){
    nodes++;
    let supported=0;for(const i of available)supported|=hi[i];
    const forced=need&~supported,k=pop(forced);if(k>room)return;
    need=(need&supported)>>>0;room-=k;
    if(!need){
      visitedLeaves++;const rem=target^used,key=rem.toString(16);
      if(!paths.has(key))paths.set(key,trail.map(i=>value(i).toString(16)));
      return;
    }
    let options=null,pivot=0,attempts=0;
    for(const j of ranks){
      const bit=1<<j;if(!(bit&need))continue;
      const a=[];for(const i of available)if(hi[i]&bit){a.push(i);if(options&&a.length>=options.length)break;}
      if(!options||a.length<options.length){options=a;pivot=bit;}
      if(options.length<=1||++attempts>=3)break;
    }
    for(const i of options){
      const a=lo[i],b=hi[i],next=[];
      intersections+=available.length;
      for(const j of available)if(!((a&lo[j])||(b&hi[j])))next.push(j);
      trail.push(i);visit(next,(need&~b)>>>0,room,used|value(i));trail.pop();
    }
    if(room){const next=available.filter(i=>!(hi[i]&pivot));visit(next,(need&~pivot)>>>0,room-1,used);}
  }
  visit(rows,required,budget,0n);
  return {n,threshold,budget,nodes,intersections,visitedLeaves,complements:[...paths]};
}