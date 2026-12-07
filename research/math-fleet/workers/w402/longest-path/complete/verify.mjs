// This checker reads only the byte trace and the maximum path order. In particular
// it receives no proposed graph, pivot domain, recursion counters, or hash table.
import { canonical } from './reference-index.mjs';
import { explorePaths, checkOrder } from './physical.mjs';
export function verify(order,wire,observer={}) {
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
    if(op>=23) {
      const delta=nat();if(delta<=0n || delta>BigInt(id))throw Error('invalid back-reference');
      const j=id-Number(delta),old=closed[j];
      if(!old || active.has(j))throw Error('use of an open branch');
      const s=old.g.length,t=g.length;
      if(s>t)throw Error('oversized source');
      let image=[];
      if(op===23) {
        if(s!==t)throw Error('isomorphism size');
        const former=canonical(old.g,old.marks,order).labels,now=canonical(g,marks,order).labels;
        former.forEach((v,k)=>{image[v]=now[k];});
      } else {
        let ordinal=0;
        const found=explorePaths(g,order,28,p=>{
          if(ordinal++!==op-24)return false;
          image=old.g.map((_,v)=>v<order?p[v]:v);
          return true;
        });
        if(!found)throw Error('missing path orientation');
      }
      if(new Set(image).size!==s)throw Error('reused vertex');
      // The image of the distinguished path is another simple path on the
      // same support, and so is again a globally longest path.
      for(let i=0;i<s;i++) {
        const v=image[i];if(v<0 || v>=t || (i<order)!==(v<order))throw Error('image range');
        if(bit(old.marks,i) && !bit(marks,v))throw Error('lost degree mark');
        for(let j=0;j<i;j++)if(bit(old.g[i],j) && !bit(g[v],image[j]))throw Error('lost edge');
      }
      observer.reuse?.(id,j,image,g,old.g);
      hash.embeddings++;seal();return;
    }
    const high=g.map(row=>degree(row)>=4),near=(u,pred)=>g.some((_,v)=>bit(g[u],v)&&pred(v));
    const badHigh=g.some((_,u)=>high[u] && near(u,v=>high[v] || bit(marks,v)));
    let ends=0,extendable=false;
    const observed=observer.pivot?Array(order).fill(null):null;
    if(!badHigh)explorePaths(g,order,512,p=>{
      checkOrder(g,p,order);hash.paths++;ends|=(1<<p[0])|(1<<p[order-1]);
      if(observed) {
        observed[p[0]]??=p;
        observed[p[order-1]]??=p;
      }
      return false;
    });
    for(let u=0;u<order;u++)if(bit(ends,u) && (g[u]>>order))extendable=true;
    if(badHigh || extendable) {if(op!==1)throw Error('expected geometric close');observer.close?.(id);seal();return;}
    if(op===1)throw Error('false geometric close');
    const u=op-2;
    if(u<0 || u>=g.length || bit(marks,u) || degree(g[u])>=3)throw Error('ineligible pivot');
    const addMark=degree(g[u])===2 && degree(marks)<2 && !near(u,v=>high[v] || bit(marks,v));
    observer.pivot?.(id,u,g,marks,observed);
    if(addMark)step(g,marks|(1<<u));
    for(let v=0;v<g.length;v++) {
      if(v===u || bit(g[u],v) || bit(marks,v))continue;
      if(degree(g[v])>=3 && near(v,w=>high[w] || bit(marks,w)))continue;
      if(bit(ends,u) && v>=order || bit(ends,v) && u>=order)continue;
      if(forbidden(g,u,v))continue;
      step(connect(g,u,v),marks);
    }
    if(!bit(ends,u) && g.length<21)step(connect(g,u,g.length),marks);
    seal();
  }
  let g=Array(order).fill(0);for(let i=1;i<order;i++)g=connect(g,i-1,i);
  step(g,0);if(off!==wire.length || active.size)throw Error('unused suffix/open branch');
  return {...hash,order,bytes:wire.length};
}
