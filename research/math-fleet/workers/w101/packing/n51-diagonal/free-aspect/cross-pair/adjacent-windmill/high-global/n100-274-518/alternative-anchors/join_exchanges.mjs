/** Compose two independently legal substitutions on disjoint subsets of
 * the same seed panel partition. The candidate pool includes substitutions
 * whose isolated global strip test fails. Every combined partition has its
 * exact raw masks reconciled again before its geometric tests. */
export function joinExchanges(target,seed,singles,gate,{maxOrder=23,maxTests=10000,keep=100}={}) {
 const key=r=>r.slice(0,3).join('/'),keys=seed.map(key),original=new Set(keys),full=BigInt('0x'+target);
 const signature=rows=>rows.map(key).sort().join(',');
 const seen=new Set(singles.map(signature)),moves=singles.map(rows=>{
   const present=new Set(rows.map(key)),keep=keys.map(k=>present.has(k));
   return {lost:keep.reduce((m,v,i)=>v?m:m|(1n<<BigInt(i)),0n),parts:rows.filter(r=>!original.has(key(r))),delta:rows.length-seed.length};
 }).filter(q=>q.lost).sort((a,b)=>a.delta-b.delta);
 const found=[],stats={moves:moves.length,pairs:0,withinOrder:0,stripRejected:0,survivors:0,capped:false};
 for(let i=0;i<moves.length;i++)for(let j=0;j<i;j++){
   const a=moves[i],b=moves[j];if((a.lost&b.lost)||seed.length+a.delta+b.delta>maxOrder)continue;
   stats.pairs++;const lost=a.lost|b.lost,boxes=seed.filter((_,k)=>!(lost&(1n<<BigInt(k)))).concat(a.parts,b.parts);
   const sig=signature(boxes);if(seen.has(sig))continue;seen.add(sig);
   if(stats.withinOrder>=maxTests){stats.capped=true;return {stats,partitions:found};}
   stats.withinOrder++;let used=0n;
   for(const v of boxes){const m=BigInt('0x'+v[2]);if(used&m)throw Error('rectangular donor collision');used|=m;}
   if(used!==full)throw Error('incomplete paired exchange');
   if(!gate(518,boxes.map(r=>r.slice(0,2))).possible){stats.stripRejected++;continue;}
   stats.survivors++;if(found.length<keep)found.push(boxes);
 }
 return {stats,partitions:found};
}
