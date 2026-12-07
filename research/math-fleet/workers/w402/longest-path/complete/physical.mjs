// Physical operations on labelled simple graphs with at most 21 vertices.
export function population(bits) {
  let count=0;
  while(bits) { bits&=bits-1; count++; }
  return count;
}
export function insertEdge(rows,u,v) {
  const result=rows.slice();
  if(v===result.length)result.push(0);
  result[u]|=1<<v;
  result[v]|=1<<u;
  return result;
}
export function checkOrder(rows,path,order) {
  if(path.length!==order || new Set(path).size!==order || path.some(v=>v<0 || v>=order))throw Error('path support');
  for(let i=1;i<order;i++)if(!(rows[path[i-1]]&(1<<path[i])))throw Error('non-edge in path');
}
// Visit a bounded subset of actual Hamilton orders on this distinguished path.
// Skipping other valid rotations can weaken pruning only.
export function explorePaths(rows,order,limit,onPath) {
  const base=Array.from({length:order},(_,i)=>i), queue=[base], seen=new Set();
  const key=p=>String.fromCharCode(...p);
  seen.add(key(base));
  for(let j=0;j<queue.length;j++) {
    const p=queue[j];
    if(onPath(p))return true;
    if(queue.length===limit)continue;
    function add(next) {
      const id=key(next);
      if(!seen.has(id)) {seen.add(id);queue.push(next);}
    }
    add(p.slice().reverse());
    const last=p[order-1];
    for(let i=0;i+2<order && queue.length<limit;i++) {
      if(rows[last]&(1<<p[i]))add(p.slice(0,i+1).concat(p.slice(i+1).reverse()));
    }
  }
  return false;
}
// A chord with a 3-, 7- or 15-edge connecting path closes a prohibited cycle.
export function admissible(rows,vertex) {
  let candidates=((1<<rows.length)-1) & ~(rows[vertex] | (1<<vertex));
  function walk(v,used,length) {
    if(length===3 || length===7 || length===15)candidates&=~(1<<v);
    if(length===15 || !(candidates&~used))return;
    for(let others=rows[v]&~used;others;others&=others-1){
      const bit=others&-others;
      walk(31-Math.clz32(bit),used|bit,length+1);
    }
  }
  walk(vertex,1<<vertex,0);
  return candidates;
}
// Independent fixed-pair path check from the opposite endpoint, by exact length.
export function verifyAdmissible(rows,u,mask) {
  for(let v=0;v<rows.length;v++){
    function reaches(here,used,left) {
      if(!left)return here===u;
      if(here===u)return false;
      for(let w=0;w<rows.length;w++) {
        if(!(used&(1<<w)) && (rows[here]&(1<<w)) && reaches(w,used|(1<<w),left-1))return true;
      }
      return false;
    }
    const ok=u!==v && !(rows[v]&(1<<u)) && ![3,7,15].some(k=>k<rows.length && reaches(v,1<<v,k));
    if(Boolean(mask&(1<<v))!==ok)throw Error('independent cycle test');
  }
}
