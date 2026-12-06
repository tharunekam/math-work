/** Search raw full-prefix covers containing each new positive board.
 * Compatible raw inventories are indexed on the low sixteen labels. The
 * mandatory-prefix union is a sound early rejection. Partial search states
 * and all successful disjoint decompositions retain their per-anchor mask. */
export function rawAnchorSweep(history,extras,anchors,minimum,maximum,indexSeedClosure,anyPrefixPartition,cliqueSquareTails=null,existingIndex=null) {
 const full=(1n<<BigInt(maximum))-1n,index=existingIndex??indexSeedClosure(history,extras,[]);
 const prefix=Array.from({length:maximum+1},(_,k)=>(1n<<BigInt(k))-1n);
 const stats={anchors:0,missing:0,excluded:0,partial:0,witness:0,inspected:0,survivingPartners:0,nodes:0,comparisons:0};
 const open=[],found=[],missingLabels=new Map(),tails=new Map();
 let cliqueNodes=0,cliqueLimits=0,largeSkipped=0;
 for(const hex of anchors){const a=BigInt("0x"+hex);if(a>full)continue;stats.anchors++;
   const pool=index.filter(full^a);stats.inspected+=pool.inspected;stats.survivingPartners+=pool.survivors.length;
   const lowest=Math.max(minimum,a.toString(2).length);
   let available=a;for(const b of pool.survivors)available|=b;
   const absent=prefix[lowest]&~available;
   if(cliqueSquareTails&&maximum<=96){
     if(pool.survivors.length>1200)largeSkipped++;
     else{const sorted=pool.survivors.sort((u,v)=>u<v?-1:u>v?1:0),members=new Set(sorted);
       const cl=cliqueSquareTails({lookup:m=>members.has(m)||undefined},
         {nrows:sorted.length,value:i=>sorted[i]},hex,maximum,22,50000);
       cliqueNodes+=cl.nodes;if(cl.limited)cliqueLimits++;
       for(const r of cl.found)if(r.n>=minimum&&!tails.has(r.n+"/"+r.remaining))tails.set(r.n+"/"+r.remaining,r);
     }
   }
   if(absent){stats.missing++;const k=(absent&-absent).toString(2).length;missingLabels.set(k,(missingLabels.get(k)??0)+1);continue;}
   const search=anyPrefixPartition(pool.survivors,a,lowest,maximum,12000000);
   stats[search.status]++;stats.nodes+=search.nodes;stats.comparisons+=search.comparisons;
   if(search.status==="partial")open.push([hex,search]);
   if(search.status==="witness")found.push([hex,search]);
 }
 return {counts:index.counts,minimum,maximum,stats,firstMissing:Object.fromEntries(missingLabels),open,found,shortTails:[...tails.values()],cliqueNodes,cliqueLimits,largeSkipped};
}
