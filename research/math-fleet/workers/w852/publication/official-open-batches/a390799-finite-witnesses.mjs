function audit(bound) {
  const prime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(d=>n%d!==0);
  const practical=m=>{
    let sums=new Set([0]);
    for(let d=1;d<=m;d++)if(m%d===0)for(const a of [...sums])sums.add(a+d);
    for(let t=1;t<=m;t++)if(!sums.has(t))return false;
    return true;
  };
  const rows=[];
  for(let n=1;n<=bound;n++){
    const roots=Array.from({length:Math.floor(Math.sqrt(n))+1},(_,j)=>j);
    const ps=roots.filter(x=>x===0||prime(2*x+1));
    const vs=roots.filter(v=>v===0||practical(2*v));
    let witnesses=0,first=null;
    for(const x of ps)for(const y of ps)for(const u of vs)if(u>0)for(const v of vs)
      if(x**4+2*y*y+u*u+3*v*v===n){witnesses++;first??={x,y,u,v,p:2*x+1,q:2*y+1};}
    if(!first)throw Error('missing witness at '+n);
    rows.push({n,witnesses,first});
  }
  return rows;
}
console.log(JSON.stringify(audit(40),null,2));

