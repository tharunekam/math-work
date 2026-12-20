const audit = function(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const stats={fields:0,evenGraphs:0,oddGraphs:0,vertices:0,neighborPairs:0,hubEdges:0,capacityChecks:0};
 for(const [p,f] of [[2,[1,1,0]],[2,[1,1,0,0]],[2,[1,0,1,0,0]],[2,[1,1,0,0,0,0]],[5,[0]],[7,[0]],[11,[0]],[13,[0]],[17,[0]],[19,[0]],[23,[0]],[29,[0]],[31,[0]],[3,[1,0]],[5,[2,0]],[7,[1,0]],[3,[1,2,0]]]){
  const d=f.length,q=p**d,mod=x=>((x%p)+p)%p,digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
  const rawAdd=(x,y)=>enc(digits(x).map((a,i)=>a+digits(y)[i])),neg=x=>enc(digits(x).map(a=>-a));
  const plus=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>rawAdd(a,b))),minus=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>plus[a][neg(b)])),sub=(a,b)=>minus[a][b];
  const raw=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let j=c.length-1;j>=d;j--)for(let i=0;i<d;i++)c[j-d+i]=mod(c[j-d+i]-c[j]*f[i]);return enc(c.slice(0,d));};
  const table=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>raw(a,b))),mul=(a,b)=>table[a][b],inv=table.map(row=>row.indexOf(1));assert(inv.slice(1).every(x=>x>0),"field");
  const all=Array.from({length:q},(_,i)=>i);stats.fields++;
  for(let k=4;k<q;k+=2){
   if(q>32&&![4,10,2*Math.floor(q/4),2*Math.floor((q-1)/2)].includes(k))continue;
   let A,T,b,abs=[];
   if(p===2){
    b=1;A=all.filter(a=>a!==0&&a!==b).slice(0,k-1);
    let pairs=all.filter(x=>x<sub(mul(b,b),x)).map(x=>[x,sub(mul(b,b),x)]);
    T=pairs.slice(0,(q-k)/2).flat();
   }else{
    b=0;const t=q-k+1, u=a=>mul(mul(a,a),inv[2]),v=a=>neg(u(a));
    const pairs=all.filter(x=>x<neg(x)).map(x=>[x,neg(x)]);
    const weight=pair=>all.slice(1).filter(a=>pair.includes(v(a))).length;
    pairs.sort((a,b)=>weight(b)-weight(a));
    T=pairs.slice(0,t/2).flat();A=all.slice(1).filter(a=>T.includes(v(a)));
    const expected=q%4===1?Math.min(2*t,q-1):t;
    assert(A.length===expected,"capacity formula");stats.capacityChecks++;
    if(expected<k-1)continue;
    A=A.slice(0,k-1);abs=A.map(u);
   }
   assert(A.length===k-1&&new Set(A).size===k-1&&!A.includes(b),"full bases");
   assert(T.length===q-k+(p===2?0:1)&&new Set(T).size===T.length,"partial size");
   const V=A.flatMap(a=>all.map(x=>[a,x])).concat(T.map(x=>[b,x]));
   const nAffine=V.length,N=nAffine+A.length,adj=Array.from({length:N},()=>new Set());
   const ae=(i,j)=>{assert(i!==j&&!adj[i].has(j),"simple");adj[i].add(j);adj[j].add(i);};
   const id=new Int32Array(q*q).fill(-1);V.forEach(([a,x],i)=>id[a*q+x]=i);
   for(let i=0;i<nAffine;i++){const [a,x]=V[i];for(const c of [...A,b]){const j=id[c*q+sub(mul(a,c),x)];if(j>i)ae(i,j);}}
   const ts=new Set(T);
   for(let i=0;i<A.length;i++)for(let x=0;x<q;x++){
    const missing=!ts.has(sub(mul(A[i],b),x));
    if(missing||(p!==2&&x===abs[i])){ae(i*q+x,nAffine+i);stats.hubEdges++;}
   }
   assert(N===k*q-(p===2?1:0),"order");
   const seen=new Uint8Array(N*N);
   for(let v=0;v<N;v++){
    assert(adj[v].size===k,"degree");const ns=[...adj[v]].sort((a,b)=>a-b);
    for(let i=0;i<k;i++){assert(adj[ns[i]].has(v),"symmetry");for(let j=i+1;j<k;j++){let z=ns[i]*N+ns[j];assert(!seen[z],"C4");seen[z]=1;stats.neighborPairs++;}}
   }
   stats[p===2?"evenGraphs":"oddGraphs"]++;stats.vertices+=N;
  }
 }
 return stats;
};
console.log(JSON.stringify(audit(),null,2));
