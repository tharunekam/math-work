/** Enumerate exact disjoint labelled panel covers up to a specified order.
 * A lower bound greedily picks labels that no available single panel can
 * jointly cover. Search always branches on an uncovered label with the
 * fewest remaining realizations. "complete" excludes both kinds of cap. */
function boundedCovers(rows, target, maxCount, nodeLimit=200000, outputLimit=500) {
  const full=BigInt('0x'+target), masks=rows.map(r=>BigInt('0x'+r[2])),index=new Map();
  function bits(m){const bs=[];for(let q=m;q;q&=q-1n)bs.push(q&-q);return bs;}
  const sizes=masks.map(m=>bits(m).length);
  for(let id=0;id<masks.length;id++)for(const b of bits(masks[id])){
    if(!index.has(b))index.set(b,[]);index.get(b).push(id);}
  for(const ids of index.values())ids.sort((i,j)=>sizes[j]-sizes[i]);
  let nodes=0,boundPruned=0,capped=false,results=[],selected=[];
  function go(rem) {
    if(!rem){results.push(selected.slice());if(results.length>=outputLimit)capped=true;return;}
    if(++nodes>nodeLimit){capped=true;return;}
    const budget=maxCount-selected.length;if(budget<=0)return;
    let first=null,options=null,best=Infinity;
    const candidates=[];
    for(const bit of bits(rem)){
      const ids=(index.get(bit)||[]).filter(i=>(masks[i]&~rem)===0n);
      if(!ids.length)return;
      let together=0n;for(const id of ids)together|=masks[id];
      candidates.push([bit,together,ids.length]);
      if(ids.length<best){best=ids.length;first=bit;options=ids;}
    }
    candidates.sort((a,b)=>a[2]-b[2]);
    let need=0,blocked=0n;
    for(const [bit,together]of candidates)if(!(bit&blocked)){
      need++;blocked|=together;if(need>budget){boundPruned++;return;}
    }
    for(const id of options){selected.push(id);go(rem^masks[id]);selected.pop();if(capped)return;}
  }
  go(full);
  return {order:maxCount,nodes,boundPruned,complete:!capped,results};
}
export {boundedCovers};