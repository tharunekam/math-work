'use strict';
// Independent finite examples for cubic-modulus witness matching.
function makeField(q) {
  let coef;
  outer: for(let c=0;c<q;c++) for(let b=0;b<q;b++) for(let a=1;a<q;a++) {
    let root=false;
    for(let x=0;x<q;x++) if((x*x*x-c*x*x-b*x-a)%q===0) {root=true;break;}
    if(!root) {coef=[a,b,c];break outer;}
  }
  function mul(x,y) {
    const x0=x%q,x1=Math.floor(x/q)%q,x2=Math.floor(x/q/q);
    const y0=y%q,y1=Math.floor(y/q)%q,y2=Math.floor(y/q/q);
    const v=[x0*y0,x0*y1+x1*y0,x0*y2+x1*y1+x2*y0,x1*y2+x2*y1,x2*y2];
    for(let k=4;k>=3;k--) for(let j=0;j<3;j++) v[k-3+j]+=v[k]*coef[j];
    return v[0]%q+q*(v[1]%q)+q*q*(v[2]%q);
  }
  function pow(x,n) {
    let z=1;
    while(n>0) {if(n%2===1) z=mul(z,x);x=mul(x,x);n=Math.floor(n/2);}
    return z;
  }
  const N=q**3-1, factors=[];
  let rest=N;
  for(let p=2;p*p<=rest;p++) if(rest%p===0) {
    factors.push(p); while(rest%p===0) rest/=p;
  }
  if(rest>1) factors.push(rest);
  let g=2;
  while(factors.some(p=>pow(g,N/p)===1)) g++;
  const log=new Int32Array(N+1), exp=new Int32Array(N);
  let h=1;
  for(let j=0;j<N;j++) {log[h]=j;exp[j]=h;h=mul(h,g);}
  if(h!==1) throw Error('incomplete generator cycle');
  return {N,log,exp};
}


function grid(q,offsets,separation) {
  const {N,log}=makeField(q);
  const E=Array.from({length:q},(_,i)=>log[q+i]).sort((a,b)=>a-b);
  const pairs=[], id=new Int32Array(2*N);id.fill(-1);
  for(let i=0;i<q;i++) for(let j=0;j<=i;j++) {
    const val=E[i]+E[j]; if(id[val]!==-1)throw Error("repeated pair sum");
    id[val]=i===j?-2:pairs.length;
    if(i!==j)pairs.push([i,j,val]);
  }
  const gr=Array.from({length:q},()=>new Set()), edge=new Map();
  const key=(u,v,d)=>[u,v,d].join(",");
  const endpoints=(u,v,d)=>{
    const d0=E[u]-E[v]+d, rows=[];
    if(Math.abs(E[u]-E[v])<=separation)return rows;
    for(const [c,e,sum] of pairs) {
      const target=sum+d0;
      if(target<0||target>=id.length||id[target]<0)continue;
      const [a,b]=pairs[id[target]];
      const list=[a,b,c,e], vals=[u,v,...list].map(i=>E[i]).sort((x,y)=>x-y);
      if(vals.some((x,i)=>i>0&&x-vals[i-1]<=separation))continue;
      rows.push(list);
    }
    return rows;
  };
  let count=0;
  for(let u=0;u<q;u++)for(let v=0;v<q;v++) {
    const l=offsets.map(d=>endpoints(u,v,d));
    const disjointCount = rows => {
      const occupied=new Set();let n=0;
      for(const row of rows)if(row.every(x=>!occupied.has(x))){row.forEach(x=>occupied.add(x));n++;}
      return n;
    };
    if(l.some(a=>disjointCount(a)<3)) continue;
    gr[u].add(v);count++;for(let k=0;k<offsets.length;k++)edge.set(key(u,v,offsets[k]),l[k]);
  }
  const order=Array.from({length:q},(_,i)=>i).sort((a,b)=>gr[b].size-gr[a].size);
  let U=[],V=Array.from({length:q},(_,i)=>i), usedU=new Set(),best;
  while(U.length<q) {
    let x=-1,newV=[];
    for(const u of order)if(!usedU.has(u)) {
      const nei=V.filter(v=>gr[u].has(v));
      if(nei.length>newV.length){x=u;newV=nei;}
    }
    if(x<0||newV.length<U.length+1)break;
    U.push(x);usedU.add(x);V=newV;best={us:U.slice(),vs:V.slice(0,U.length)};
  }
  if(!best)throw Error("no complete matrix");
  const k=2, U2=best.us.slice(0,k),V2=best.vs.slice(0,k), req=[];
  for(const u of U2)for(const v of V2)for(const d of offsets) req.push({u,v,d,rows:edge.get(key(u,v,d))});
  req.sort((a,b)=>a.rows.length-b.rows.length);
  let calls=0;
  function select(i,used,out){
    if(i===req.length)return out;if(++calls>5e5)return null;
    const {u,v,d,rows}=req[i];
    for(const row of rows) {
      if(row.some(x=>used.has(x)))continue;
      const nu=new Set(used);row.forEach(x=>nu.add(x));
      const r=select(i+1,nu,out.concat([{u:E[u],v:E[v],d,positive:row.slice(0,2).map(x=>E[x]),negative:row.slice(2).map(x=>E[x])}]));
      if(r)return r;
    }
    return null;
  }
  const matched=select(0,new Set([...U2,...V2]),[]);
  if(matched) for(const row of matched) {
    if(row.positive[0]+row.positive[1]-row.negative[0]-row.negative[1]!==row.u-row.v+row.d)throw Error("bad row");
  }
  if(q===73 && (!matched || best.us.length<8)) throw Error('required signed matrix and common matching');
  return {q,separation,offsets,goodEdges:count,k:best.us.length,us:best.us.map(x=>E[x]),vs:best.vs.map(x=>E[x]),matched,calls};
}
for(const q of [47,59,73]) console.log(JSON.stringify(grid(q,[-1,1],Math.floor(q**3/2000))));
