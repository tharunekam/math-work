// Reconstruct a known injective edge map by ranking the admissible images of
// the most constrained unmapped vertex. Every excluded image fails a necessary
// degree, mark, edge or longest-path-support condition.
export function mapRank(order, source, marks, target, live, wanted, supplied) {
  const assigned = Array(source.length).fill(-1);
  const available = (1<<target.length)-1, pathMask=(1<<order)-1;
  const degree = row => {let count=0;for(let s=row;s;s&=s-1)count++;return count;};
  const sd=source.map(degree), td=target.map(degree);
  const base=source.map((row,i)=>{
    let domain=0;
    for(let j=0;j<target.length;j++)if((i<order)===(j<order)&&sd[i]<=td[j]&&
      (!(marks&(1<<i)) || (live&(1<<j))))domain|=1<<j;
    return domain;
  });
  let unused=available, code=0n, scale=1n, hints=0, used=0;
  let remaining=BigInt(supplied??0);
  while(used<source.length) {
    let best=-1, width=target.length+1, bestDomain=0;
    for(let i=0;i<source.length;i++)if(assigned[i]<0){
      const domain=base[i]&unused, n=degree(domain);
      if(n<width || (n===width && sd[i]>sd[best])){best=i;width=n;bestDomain=domain;}
    }
    if(!bestDomain)throw Error('empty domain for the proposed graph map');
    let choice;
    if(wanted){
      const j=wanted[best];if(!(bestDomain&(1<<j)))throw Error('lost witness');
      choice=degree(bestDomain&((1<<j)-1));
      code+=scale*BigInt(choice);
    }else {choice=Number(remaining%BigInt(width));remaining/=BigInt(width);}
    if(choice)hints++;
    scale*=BigInt(width);
    let d=bestDomain;
    while(choice-->0)d&=d-1;
    const j=31-Math.clz32(d&-d);
    assigned[best]=j;unused^=1<<j;used++;
    for(let s=source[best];s;s&=s-1)base[31-Math.clz32(s&-s)]&=target[j];
  }
  if(remaining!==0n)throw Error('unused map advice');
  return {assigned,code,scale,hints};
}

// For each longest path on its original ordered support, record a short
// sequence of legal consecutive Pósa rotations in the actual graph. A step
// chooses either reversal or one of the last vertex's witnessed chords.
export function rotations(rows,order,limit,accept){
  const base=Array.from({length:order},(_,i)=>i), q=[[base,0n]], seen=new Set();
  const key=p=>String.fromCharCode(...p);seen.add(key(base));
  for(let j=0;j<q.length;j++){
    const [path,route]=q[j];if(accept(path,route))return true;
    if(q.length===limit)continue;
    const add=(p,r)=>{const k=key(p);if(!seen.has(k)){seen.add(k);q.push([p,r]);}};
    const last=path[order-1], moves=[-1];
    for(let i=0;i+2<order;i++)if(rows[last]&(1<<path[i]))moves.push(i);
    for(let k=0;k<moves.length&&q.length<limit;k++){
      const i=moves[k], p=i<0?path.slice().reverse():path.slice(0,i+1).concat(path.slice(i+1).reverse());
      const v=BigInt(k+1), code=(route<<5n)|v;
      add(p,code);
    }
  }
  return false;
}

export function recoverRoute(rows,order,code){
  const steps=[];for(let r=code;r;r>>=5n)steps.push(Number(r%32n)-1);
  let path=Array.from({length:order},(_,i)=>i);
  for(const k of steps.reverse()){
    if(k===0){path=path.slice().reverse();continue;}
    const last=path[order-1],moves=[];
    for(let i=0;i+2<order;i++)if(rows[last]&(1<<path[i]))moves.push(i);
    const i=moves[k-1];if(i===undefined)throw Error('nonexistent rotation chord');
    path=path.slice(0,i+1).concat(path.slice(i+1).reverse());
  }
  return path;
}
