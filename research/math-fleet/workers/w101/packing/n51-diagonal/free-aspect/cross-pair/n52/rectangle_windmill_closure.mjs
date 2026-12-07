export function lineJoinClosure(side,allowedHex,modules,limit=100000) {
  const allowed=BigInt("0x"+allowedHex),seen=new Set(),pool=[],edgeBuckets=new Map();
  let comparisons=0;
  function add(w,h,mask,T) {
    if(Math.max(w,h)>side||(mask&~allowed))return;
    if(w>h){[w,h]=[h,w];T=T.map(([k,x,y,a,b])=>[k,y,x,b,a])}
    const m=mask.toString(16),key=w+","+h+","+m;
    if(!seen.has(key)){seen.add(key);pool.push({w,h,m,T})}
  }
  for(let k=1;k<=allowedHex.length*4;k++){const m=1n<<BigInt(k-1);if(m&allowed)add(k,k+1,m,[[k,0,0,k,k+1]])}
  for(const p of modules)add(p.w,p.h,BigInt("0x"+p.m),p.T);
  for(let i=0;i<pool.length;i++){
    if(pool.length>limit)return {complete:false,pool,comparisons};
    const p=pool[i],a=BigInt("0x"+p.m);
    for(const [w,h] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
      if(!edgeBuckets.has(w))edgeBuckets.set(w,[]);
      const prev=edgeBuckets.get(w);
      for(const [j,d] of prev){
        comparisons++;
        if(h+d>side)continue;
        const q=pool[j],b=BigInt("0x"+q.m);if(a&b)continue;
        const key=Math.min(w,h+d)+","+Math.max(w,h+d)+","+(a|b).toString(16);if(seen.has(key))continue;
        const rects=[];
        for(const [v,y] of [[p,0],[q,h]])for(let [k,x,z,dx,dy] of v.T){
          if(v.w!==w)[x,z,dx,dy]=[z,x,dy,dx];rects.push([k,x,z+y,dx,dy]);
        }
        add(w,h+d,a|b,rects);
      }
      prev.push([i,h]);
    }
  }
  return {complete:true,pool,comparisons};
}
export function closeWindmills(side,mask,modules,windmill,roundCap=12) {
  let pool=modules,rounds=[];const n=BigInt("0x"+mask).toString(2).replaceAll("0","").length;
  for(let i=0;i<roundCap;i++){
    const r=lineJoinClosure(side,mask,pool),full=r.pool.find(p=>p.w===side&&p.h===side&&p.m===mask);
    if(full)return {status:"found",rounds,full};
    if(!r.complete)return {status:"limited by rectangle count",rounds,states:r.pool.length};
    const z=windmill(r.pool,side,n,50000000);
    rounds.push({line_join_states:r.pool.length,line_join_comparisons:r.comparisons,windmill_joins:z.joins,windmill_compatible:z.compatible,added:z.added.length});
    if(z.limited)return {status:"incomplete windmill round",rounds};
    if(!z.added.length)return {status:"closed",rounds};
    pool=r.pool.concat(z.added);
    for(const p of z.added)if(p.w===side&&p.h===side&&p.m===mask)return {status:"found",rounds,full:p};
  }
  return {status:"round limit",rounds};
}
