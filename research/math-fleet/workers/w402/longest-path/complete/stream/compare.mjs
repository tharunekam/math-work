// Verify the literal embedding and path witnesses in an untrusted table. The
// checker contains no graph canonicalizer and no Hamilton-order enumerator.
export function compareSearches(order,wire,bank) {
  const table=[];let ptr=0;
  while(ptr<bank.length) {
    const length=bank[ptr++];
    if(length<order || length>21)throw Error('invalid witness arity');
    const row=[];let word=0,width=0;
    while(row.length<length) {
      if(width<5){if(ptr>=bank.length)throw Error('truncated witness');word|=bank[ptr++]<<width;width+=8;}
      row.push(word&31);word>>>=5;width-=5;
    }
    if(word)throw Error('witness padding');
    table.push(row);
  }
  const costs={old_calls:0,simultaneous_calls:0,directed_calls:0,tested_targets:0,pivots:0};
  const closed=[],active=new Set(),hash={nodes:0,embeddings:0,paths:0,cycle_queries:0};
  let off=0,next=0;
  const bit=(row,v)=>Boolean(row&(1<<v));
  const degree=row=>{let d=0;for(let b=row;b;b&=b-1)d++;return d;};
  const take=()=>{if(off>=wire.length)throw Error('truncated trace');return wire[off++];};
  const nat=()=>{let n=0n,shift=0n;for(let i=0;i<13;i++){const b=take();n|=BigInt(b&127)<<shift;if(b<128)return n;shift+=7n;}throw Error('overlong integer');};
  function connect(g,u,v) {
    const c=g.slice();
    if(v===c.length)c.push(0);
    c[u]=c[u]+2**v;c[v]=c[v]+2**u;
    return c;
  }
  // Start at the candidate neighbor, not the pivot. Seek one fixed length at a time.
  function forbidden(g,u,v) {
    function search(here,used,left) {
      costs.directed_calls++;
      if(left===0)return here===u;
      if(here===u)return false;
      for(let bits=g[here]&~used;bits;bits&=bits-1) {
        const one=bits&-bits;
        if(search(31-Math.clz32(one),used|one,left-1))return true;
      }
      return false;
    }
    hash.cycle_queries++;
    return [3,7,15].some(d=>d<g.length && search(v,1<<v,d));
  }
  function step(g,marks) {
    const id=next++,op=take();hash.nodes++;
    active.add(id);
    function seal() {active.delete(id);closed[id]={g,marks};}
    if(op===23) {
      const delta=nat();if(delta<=0n || delta>BigInt(id))throw Error('invalid back-reference');
      const j=id-Number(delta),old=closed[j];
      if(!old || active.has(j))throw Error('use of an open branch');
      const s=old.g.length,t=g.length;
      if(s>t)throw Error('oversized source');
      const image=table[Number(nat())];
      if(!image || image.length!==s)throw Error('reference witness arity');
      if(new Set(image).size!==s)throw Error('reused vertex');
      // The image of the distinguished path is another simple path on the
      // same support, and so is again a globally longest path.
      for(let i=0;i<s;i++) {
        const v=image[i];if(v<0 || v>=t || (i<order)!==(v<order))throw Error('image range');
        if(bit(old.marks,i) && !bit(marks,v))throw Error('lost degree mark');
        for(let j=0;j<i;j++)if(bit(old.g[i],j) && !bit(g[v],image[j]))throw Error('lost edge');
      }
      hash.embeddings++;seal();return;
    }
    const high=g.map(row=>degree(row)>=4),near=(u,pred)=>g.some((_,v)=>bit(g[u],v)&&pred(v));
    const badHigh=g.some((_,u)=>high[u] && near(u,v=>high[v] || bit(marks,v)));
    if(op===1) {if(!badHigh)throw Error('false geometric close');seal();return;}
    let ends=0;
    const u=op>=50 ? op-50 : op>=26 ? op-26 : op-2;
    const witnesses=op>=50 ? Number(nat()) : Number(op>=26);
    if(witnesses>order)throw Error('endpoint witness count');
    for(let i=0;i<witnesses;i++) {
      const path=table[Number(nat())];
      if(!path || path.length!==order || new Set(path).size!==order ||
          path.some(v=>v<0 || v>=order))throw Error('path support');
      for(let t=1;t<path.length;t++)if(!bit(g[path[t-1]],path[t]))throw Error('missing path edge');
      hash.paths++;ends|=(1<<path[0])|(1<<path[order-1]);
    }
    if(u<0 || u>=g.length || bit(marks,u) || degree(g[u])>=3)throw Error('ineligible pivot');
    let candidates=0;
    for(let v=0;v<g.length;v++){
      if(v===u||bit(g[u],v)||bit(marks,v))continue;
      if(degree(g[v])>=3 && near(v,w=>high[w]||bit(marks,w)))continue;
      if(bit(ends,u)&&v>=order || bit(ends,v)&&u>=order)continue;
      candidates|=1<<v;
    }
    if(candidates)costs.pivots++;
    function oldFront(here,used,depth){
      costs.old_calls++;
      if(depth===0)return 1<<here;
      let output=0;
      for(let bits=g[here]&~used;bits;bits&=bits-1){
        const b=bits&-bits;output|=oldFront(31-Math.clz32(b),used|b,depth-1);
      }
      return output;
    }
    function sweep(here,used,depth,left){
      costs.simultaneous_calls++;
      if(left===0)return 0;
      if(depth===0)return left&~(1<<here);
      if(!(left&~used))return left;
      for(let bits=g[here]&~used;bits&&left;bits&=bits-1){
        const b=bits&-bits;left=sweep(31-Math.clz32(b),used|b,depth-1,left);
      }
      return left;
    }
    let oldMask=0,allowed=candidates;
    if(candidates)for(const len of [3,7,15])if(len<g.length){
      oldMask|=oldFront(u,1<<u,len);
      if(allowed)allowed=sweep(u,1<<u,len,allowed);
    }
    if(allowed!==(candidates&~oldMask))throw Error('Different allowed set');
    const addMark=degree(g[u])===2 && degree(marks)<2 && !near(u,v=>high[v] || bit(marks,v));
    if(addMark)step(g,marks|(1<<u));
    for(let v=0;v<g.length;v++) {
      if(v===u || bit(g[u],v) || bit(marks,v))continue;
      if(degree(g[v])>=3 && near(v,w=>high[w] || bit(marks,w)))continue;
      if(bit(ends,u) && v>=order || bit(ends,v) && u>=order)continue;
      costs.tested_targets++;
      const blocked=forbidden(g,u,v);
      if(blocked===bit(allowed,v))throw Error("Target disagreement");
      if(blocked)continue;
      step(connect(g,u,v),marks);
    }
    if(!bit(ends,u) && g.length<21)step(connect(g,u,g.length),marks);
    seal();
  }
  let g=Array(order).fill(0);for(let i=1;i<order;i++)g=connect(g,i-1,i);
  step(g,0);if(off!==wire.length || active.size)throw Error('unused suffix/open branch');
  return {...hash,...costs,order,wire_bytes:wire.length,bank_bytes:bank.length,table_entries:table.length};
}
