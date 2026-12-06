/** Find a disjoint cover of an oblong inventory by physical panels.
 * Singles and adjacent pairs form a path. We solve that part exactly at every
 * node and branch only on panels containing three or more raw labels.
 * The returned cover is feasible even when the search budget is reached. */
function pathPanelCover(rows, target, limit=20000) {
  const full=BigInt('0x'+target), singleton=new Map(), pair=new Map(), seen=new Set(), complex=[];
  function bits(x){let a=[];while(x){const b=x&-x;a.push(b);x^=b;}return a;}
  for(let id=0;id<rows.length;id++) {
    const mask=BigInt('0x'+rows[id][2]);if(mask&~full||!mask||seen.has(mask))continue;
    seen.add(mask);const bs=bits(mask);
    if(bs.length===1) singleton.set(mask,id);
    else if(bs.length===2&&bs[0]*2n===bs[1])pair.set(mask,id);
    else complex.push({mask,id,bs});
  }
  for(const bit of bits(full))if(!singleton.has(bit))throw Error('Single raw oblong unavailable');
  const pathMemo=new Map();
  function path(rem,collect=false) {
    if(!collect&&pathMemo.has(rem))return pathMemo.get(rem);
    let count=0,ids=[];
    for(let r=rem;r;) {
      const bit=r&-r,p=bit*3n;
      if((r&p)===p&&pair.has(p)){r^=p;if(collect)ids.push(pair.get(p));}
      else{r^=bit;if(collect)ids.push(singleton.get(bit));}
      count++;
    }
    if(collect)return ids;
    if(pathMemo.size<150000)pathMemo.set(rem,count);
    return count;
  }
  let best=path(full),bestIds=path(full,true),nodes=0,stopped=false;
  const selected=[];
  function search(rem, candidates) {
    if(++nodes>limit){stopped=true;return;}
    const base=path(rem);
    if(base+selected.length<best){best=base+selected.length;bestIds=selected.concat(path(rem,true));}
    if(!candidates.length)return;
    // Removing the union of all remaining non-path panels gives a lower
    // bound: a path matching covering the other vertices can save at most
    // one panel per adjacent boundary connection to a removed vertex.
    let union=0n;const frequency=new Map();
    for(const c of candidates){union|=c.mask;for(const b of c.bs)frequency.set(b,(frequency.get(b)||0)+1);}
    // Each panel outside the path consumes only labels in the union.
    // A single or pair covering any outside label consumes at least one
    // such panel; restricting its labels to the outside can never create
    // more than one path panel. At least one additional non-path panel
    // is needed to improve the incumbent at this node.
    if(selected.length+path(rem&~union)+1>=best)return;
    let pivot=0n,top=0;for(const [b,k]of frequency)if(k>top){top=k;pivot=b;}
    const hit=[],miss=[];for(const c of candidates)(c.mask&pivot?hit:miss).push(c);
    hit.sort((a,b)=>path(rem^a.mask)-path(rem^b.mask)||b.bs.length-a.bs.length);
    for(const c of hit){
      selected.push(c.id);search(rem^c.mask,miss.filter(d=>(d.mask&c.mask)===0n));selected.pop();
      if(stopped)return;
    }
    search(rem,miss);
  }
  search(full,complex);
  let used=0n;
  for(const id of bestIds){const m=BigInt('0x'+rows[id][2]);if(used&m)throw Error('Overlapping cover');used|=m;}
  if(used!==full||bestIds.length!==best)throw Error('Invalid cover');
  return {count:best,ids:bestIds,nodes,complete:!stopped,complex:complex.length};
}
export {pathPanelCover};