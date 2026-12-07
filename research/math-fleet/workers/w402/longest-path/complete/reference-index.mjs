// These routines propose reuse. Each lookup returns the complete prior graph
// and a concrete substitution. The caller checks every old edge and degree mark.
export function embedding(old, rows, marked, image, pathOrder) {
  if(image.length!==old.rows.length || new Set(image).size!==image.length)return false;
  for(let i=0;i<image.length;i++) {
    const v=image[i];
    if(v<0 || v>=rows.length || (i<pathOrder)!==(v<pathOrder))return false;
    if((old.marked&(1<<i)) && !(marked&(1<<v)))return false;
    for(let bits=old.rows[i];bits;bits&=bits-1) {
      const j=31-Math.clz32(bits&-bits);
      if(!(rows[v]&(1<<image[j])))return false;
    }
  }
  return true;
}

export function canonical(rows, marked, order) {
  const vertices=rows.map((_,i)=>i);
  const original=vertices.map(v=>2*Number(v>=order)+Number(Boolean(marked&(1<<v))));
  let color=original.slice(), count=new Set(color).size;
  for(let round=0;round<rows.length;round++) {
    const signature=vertices.map(v=>{
      const adjacent=[];
      for(let b=rows[v];b;b&=b-1)adjacent.push(color[31-Math.clz32(b&-b)]);
      adjacent.sort((a,b)=>a-b);
      return String.fromCharCode(65+color[v])+':'+adjacent.map(k=>String.fromCharCode(65+k)).join('');
    });
    const alphabet=[...new Set(signature)].sort(), ids=new Map(alphabet.map((word,j)=>[word,j]));
    color=signature.map(word=>ids.get(word));
    if(alphabet.length===count)break;
    count=alphabet.length;
  }
  const labels=vertices.slice().sort((a,b)=>color[a]-color[b] || a-b), inverse=[];
  labels.forEach((v,i)=>{inverse[v]=i;});
  const matrix=labels.map(v=>{
    let result=0;
    for(let b=rows[v];b;b&=b-1)result|=1<<inverse[31-Math.clz32(b&-b)];
    return result.toString(36);
  });
  return {key:labels.map(v=>original[v]).join('')+':'+matrix.join('.'),labels};
}

export function positiveIndex(order, counters) {
  const root={state:null,next:new Map()};
  function facts(rows, marked, image) {
    const inverse=Array(rows.length);
    image.forEach((newLabel,oldLabel)=>{inverse[newLabel]=oldLabel;});
    for(let i=order;i<rows.length;i++)inverse[i]=i;
    const known=[];
    for(let i=order;i<rows.length;i++)known.push(460+i);
    for(let v=0;v<rows.length;v++){
      if(marked&(1<<v))known.push(500+inverse[v]);
      for(let bits=rows[v]&((1<<v)-1);bits;bits&=bits-1) {
        const u=31-Math.clz32(bits&-bits), a=inverse[u], b=inverse[v];
        if(Math.max(a,b)<order && Math.abs(a-b)===1)continue;
        known.push(Math.max(a,b)*21+Math.min(a,b));
      }
    }
    return known.sort((a,b)=>a-b);
  }
  function remember(rows,marked,identity) {
    let node=root;
    for(const item of facts(rows,marked,identity)) {
      if(node.state)return;
      if(!node.next.has(item))node.next.set(item,{state:null,next:new Map()});
      node=node.next.get(item);
    }
    node.state={rows,marked};
    node.next.clear();
  }
  function lookup(rows,marked,image) {
    const sorted=facts(rows,marked,image);
    function find(node,start) {
      if(node.state)return node.state;
      for(let i=start;i<sorted.length;i++) {
        const child=node.next.get(sorted[i]);
        if(child) { const old=find(child,i+1); if(old)return old; }
      }
      return null;
    }
    const old=find(root,0);
    if(!old)return false;
    const map=old.rows.map((_,i)=>i<order?image[i]:i);
    if(!embedding(old,rows,marked,map,order))throw Error('invalid positive containment');
    counters.positive_reuses++;
    if(counters.traceReuse)counters.traceReuse(old,map);
    return true;
  }
  return {lookup,remember};
}
