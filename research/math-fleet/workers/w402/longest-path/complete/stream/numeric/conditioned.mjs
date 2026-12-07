// Reconstruct a known injective edge map by ranking the admissible images of
// the most constrained unmapped vertex. Every excluded image fails a necessary
// degree, mark, edge or longest-path-support condition.
export function mapRank(order, source, marks, target, live, wanted, supplied) {
  const assigned = Array(source.length).fill(-1);
  const available = (1<<target.length)-1;
  const degree = row => {let count=0;for(let s=row;s;s&=s-1)count++;return count;};
  const sd=source.map(degree), td=target.map(degree);
  const signature=(g,d,m,i)=>{let code=0;for(let v=0;v<g.length;v++)if(g[i]&(1<<v)){for(let k=1;k<=4;k++)if(d[v]>=k)code+=2**(5*(k-1));if(m&(1<<v))code+=2**20;}return code;};
  const ss=source.map((_,i)=>signature(source,sd,marks,i)),ts=target.map((_,i)=>signature(target,td,live,i));
  const fits=(a,b)=>{for(let k=0;k<5;k++)if(((a>>>(5*k))&31)>((b>>>(5*k))&31))return false;return true;};
  const base=source.map((row,i)=>{
    let domain=0;
    for(let j=0;j<target.length;j++)if((i<order)===(j<order)&&sd[i]<=td[j]&&
      (!(marks&(1<<i)) || (live&(1<<j))) && fits(ss[i],ts[j]))domain|=1<<j;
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
  const base=Array.from({length:order},(_,i)=>i), q=[[base,0n,1n]], seen=new Set();
  const key=p=>String.fromCharCode(...p);seen.add(key(base));
  for(let j=0;j<q.length;j++){
    const [path,route,scale]=q[j];if(accept(path,route))return true;
    if(q.length===limit)continue;
    const add=(p,r,weight)=>{const k=key(p);if(!seen.has(k)){seen.add(k);q.push([p,r,weight]);}};
    const last=path[order-1], moves=[-1];
    for(let i=0;i+2<order;i++)if(rows[last]&(1<<path[i]))moves.push(i);
    for(let k=0;k<moves.length&&q.length<limit;k++){
      const i=moves[k], p=i<0?path.slice().reverse():path.slice(0,i+1).concat(path.slice(i+1).reverse());
      const v=BigInt(k+1), code=route+scale*v;
      add(p,code,scale*BigInt(moves.length));
    }
  }
  return false;
}

export function recoverRoute(rows,order,code){
  let path=Array.from({length:order},(_,i)=>i);
  while(code>0n){
    const last=path[order-1],moves=[-1];
    for(let i=0;i+2<order;i++)if(rows[last]&(1<<path[i]))moves.push(i);
    const x=code-1n, k=Number(x%BigInt(moves.length));code=x/BigInt(moves.length);
    const i=moves[k];path=i<0?path.slice().reverse():path.slice(0,i+1).concat(path.slice(i+1).reverse());
  }
  return path;
}

// Endpoint-directed rotations need no full path table. The final one or two
// rotations are recovered from the graph and named endpoint itself.
export function nextPaths(rows,path) {
  const n=path.length,out=[];
  for(let i=0;i+2<n;i++)if(rows[path[n-1]]&(1<<path[i]))
    out.push(path.slice(0,i+1).concat(path.slice(i+1).reverse()));
  for(let i=2;i<n;i++)if(rows[path[0]]&(1<<path[i]))
    out.push(path.slice(0,i).reverse().concat(path.slice(i)));
  return out;
}
const endpoint=(p,u)=>p[0]===u || p[p.length-1]===u;
export function finishPath(g,p,u,depth) {
  if(endpoint(p,u))return p;
  if(depth===0)return null;
  for(const child of nextPaths(g,p)){
    const final=finishPath(g,child,u,depth-1);
    if(final)return final;
  }
  return null;
}
export function endpointCode(g,order,u){
  const base=Array.from({length:order},(_,i)=>i), q=[[base,0n,1n]];
  const seen=new Set([base.join(',')]);
  for(let j=0;j<q.length;j++){
    const [p,code,scale]=q[j];
    if(finishPath(g,p,u,2))return code;
    const kids=nextPaths(g,p);
    for(let k=0;k<kids.length;k++){
      const c=kids[k],id=c.join(',');if(seen.has(id))continue;seen.add(id);
      if(q.length>=8192)throw Error('endpoint search bound');
      q.push([c,code+scale*BigInt(k+1),scale*BigInt(kids.length)]);
    }
  }
  throw Error('claimed endpoint unavailable');
}
export function endpointDecode(g,order,u,code){
  let p=Array.from({length:order},(_,i)=>i);
  while(code){const kids=nextPaths(g,p),size=BigInt(kids.length);
    if(!size)throw Error('empty rotation family');
    const v=code-1n;p=kids[Number(v%size)];code=v/size;}
  const q=finishPath(g,p,u,2);if(!q)throw Error('unexposed endpoint');return q;
}
