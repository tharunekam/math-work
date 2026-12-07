/** A square dissection into five indexed panels must cover each target
 * label using at most five donor masks. Six labels occurring pairwise in
 * disjoint donor families form a checkable obstruction. */
export function fivePanelLabelObstruction(required,donorMasks,budget=1600) {
 const all=BigInt("0x"+required),peers=new Map();let union=0n;
 for(const m of donorMasks){union|=m;for(let t=m;t;){const b=t&-t;t^=b;peers.set(b,(peers.get(b)??0n)|m);}}
 const missing=all&~union;if(missing)return {missing:missing.toString(16)};
 const count=m=>{let k=0;for(;m;m^=m&-m)k++;return k;};
 const rank=[...peers].map(([b,m])=>[b,m,count(m)]).sort((a,b)=>a[2]-b[2]),trail=[];let nodes=0;
 function search(i,remaining){if(trail.length===6)return true;
   if(++nodes>budget||count(remaining)<6-trail.length)return false;
   for(;i<rank.length;i++){const[b,m]=rank[i];if(!(remaining&b))continue;remaining^=b;
     trail.push(b);if(search(i+1,remaining&~m))return true;trail.pop();if(nodes>budget)break;}
   return false;}
 return search(0,all)?{six:trail.map(b=>b.toString(2).length),nodes}:null;
}
