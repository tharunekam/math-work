function partitionPhysicalRank(words,rank,limit) {
 const accepted=new Set(words), seen=new Set();
 const full=(1n<<45n)-1n, high=Array.from({length:46},(_,i)=>BigInt(i)),pow=high.map(x=>1n<<x),masks=high.map(x=>(1n<<x)-1n);
 const caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];
 function board(w){let nope=0n;for(let d=1;d<=14;d++)nope|=(w>>high[d])&(w>>high[2*d])&(w>>high[3*d]);return full^nope;}
 function pop(i){i-=i>>>1&0x55555555;i=(i&0x33333333)+(i>>>2&0x33333333);return Math.imul((i+(i>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
 let total=0,maxFront=0,flips=0;
 function visit(start,n,k,w,b){
   total++;
   if(!k){if(start){const st=total;visit(0,22,23-rank,w,b);maxFront=Math.max(maxFront,total-st)}else {const x=Number(w);if(!accepted.has(x)||seen.has(x))throw Error("spurious word or repetition");seen.add(x)}return}
   if(!n||caps[n]<k||pop(Number((b>>high[start])&masks[n]))<k)return;
   const s=start+n-1;visit(start,n-1,k,w,b);
   if(b&pow[s]){flips++;const y=w|pow[s];visit(start,n-1,k-1,y,board(y))}
 }
 const pieces=[], joins=[];
 function ensure(n,k,w,b) {
    const old=total;visit(22,n,k,w,b);const calls=total-old;
    return {n,k,word:String(w),calls};
 }
 function build(n,k,w,b){
    seen.clear();const item=ensure(n,k,w,b);
    if(item.calls<=limit||k===0||n===0){item.index=pieces.length;pieces.push(item);return {leaf:item.index}}
    const s=22+n-1;const left=build(n-1,k,w,b);
    let right=null;
    if(b&pow[s]){const added=w|pow[s];right=build(n-1,k-1,added,board(added));}
    const index=joins.length;joins.push({...item,left,right});return{join:index};
 }
 const root=ensure(23,rank,0n,full);if(seen.size!==accepted.size)throw Error("missing board");
 const key=build(23,rank,0n,full);
 if(key.join!==joins.length-1)throw Error("root mismatch");
 return {rank,threshold:limit,root,pieces,joins,max_front_for_one_suffix:maxFront};
}
module.exports = {partitionPhysicalRank};
