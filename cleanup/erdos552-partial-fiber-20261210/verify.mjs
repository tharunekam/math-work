// Exact partial-fiber construction regression; no third-party dependencies.
const audit = function audit(){
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const stats={fields:0,graphs:0,vertices:0,edges:0,neighborPairs:0,removedEdges:0,addedVertices:0,bandOrders:0};
 // Monic irreducibles x^d + sum f_i x^i; d=1 represents prime fields.
 const configs=[[3,[0]],[5,[0]],[7,[0]],[11,[0]],[13,[0]],[17,[0]],[19,[0]],[23,[0]],[29,[0]],[31,[0]],[3,[1,0]],[5,[2,0]],[3,[1,2,0]],[2,[1,1]],[2,[1,1,0]],[2,[1,1,0,0]],[2,[1,0,1,0,0]]];
 for(const [p,f] of configs){
   const d=f.length,q=p**d,mod=x=>((x%p)+p)%p;
   const digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p);
   const enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
   const add=(x,y)=>enc(digits(x).map((a,i)=>a+digits(y)[i]));
   const neg=x=>enc(digits(x).map(a=>-a));
   const mul=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let j=c.length-1;j>=d;j--)for(let i=0;i<d;i++)c[j-d+i]=mod(c[j-d+i]-c[j]*f[i]);return enc(c.slice(0,d));};
   const inv=Array(q).fill(0);for(let a=1;a<q;a++){for(let b=1;b<q;b++)if(mul(a,b)===1)inv[a]=b;assert(inv[a]!==0,"nonfield");}
   let delta=1;
   if(p!==2){const squares=new Set(Array.from({length:q-1},(_,i)=>mul(i+1,i+1)));delta=Array.from({length:q-1},(_,i)=>i+1).find(x=>!squares.has(x));assert(delta!==undefined,"nonsquare");}
   const pair=(a)=>mul(delta,inv[a]);
   const pairs=[];for(let a=1;a<q;a++)if(a<pair(a))pairs.push([a,pair(a)]);
   const beta=b=>add(neg(delta),neg(b));const Bpairs=[];let fixed=null;
   for(let b=0;b<q;b++){if(b<beta(b))Bpairs.push([b,beta(b)]);else if(b===beta(b)){assert(fixed===null,"two fixed");fixed=b;}}
   assert(p===2?fixed===null:fixed!==null,"fixedpoint");
   stats.fields++;
   for(let k=2;k<=q-2;k+=2){
    if(k>2*pairs.length)continue;
    for(let r=k+1;r<=q-1;r++){
     if(q>11 && ![k+1,q-1,Math.floor((k+q)/2)].includes(r))continue;
     if(q>19 && ![2,4,q-3,q-2,2*Math.floor(q/4)].includes(k))continue;
     const selected=pairs.slice(0,k/2).flat();const selset=new Set(selected);
     const A=selected.concat(Array.from({length:q-1},(_,i)=>i+1).filter(a=>!selset.has(a)).slice(0,r-k));
     assert(A.length===r,"base length");
     for(let t=0;t<=q;t++){
      if(p===2&&t%2)continue;
      if(q>11&&![0,1,2,3,q-2,q-1,q].includes(t))continue;
      const T=Bpairs.slice(0,Math.floor(t/2)).flat();if(t%2)T.push(fixed);assert(T.length===t&&new Set(T).size===t&&T.every(b=>T.includes(beta(b))),"T");
      const N=r*q+t,adj=Array.from({length:N},()=>new Set());
      const insert=(a,b)=>{assert(a!==b&&!adj[a].has(b),"duplicate");adj[a].add(b);adj[b].add(a);};
      const remove=(a,b)=>{assert(adj[a].delete(b)&&adj[b].delete(a),"missing correction edge");stats.removedEdges++;};
      for(let a=0;a<r;a++)for(let c=a+1;c<r;c++)if(Math.min(c-a,r-c+a)<=k/2)for(let b=0;b<q;b++)insert(a*q+b,c*q+add(mul(A[a],A[c]),neg(b)));
      for(let j=0;j<t;j++)for(let a=0;a<k;a++)insert(r*q+j,a*q+neg(T[j]));
      const touched=new Set();
      for(let j=0;j<t;j++)for(let a=0;a<k;a++){
        const c=A.indexOf(pair(A[a])),u=a*q+neg(T[j]),v=c*q+neg(beta(T[j]));
        assert(c>=0&&c<k&&u!==v,"pair closure");
        if(u<v){assert(!touched.has(u)&&!touched.has(v),"correction not matching");touched.add(u);touched.add(v);remove(u,v);}
      }
      assert(touched.size===k*t,"wrong matching size");
      const seen=new Uint8Array(N*N);let degrees=0;
      for(let v=0;v<N;v++){
        assert(adj[v].size===k,"degree");
        degrees+=adj[v].size;
        const ns=Array.from(adj[v]).sort((a,b)=>a-b);
        for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){const idx=ns[i]*N+ns[j];assert(seen[idx]===0,"four-cycle");seen[idx]=1;stats.neighborPairs++;}
      }
      assert(degrees===N*k,"edge count");
      stats.graphs++;stats.vertices+=N;stats.edges+=degrees/2;stats.addedVertices+=t;
     }
    }
   }
 }
 // Uniform band containment at q=k+2c+1 for every c>=2 (odd q).
 // This checks arithmetic, not the prime-power premise.
 for(let c=2;c<=100;c++)for(let k=2;k<=1000;k+=2){
   const q=k+2*c+1,L=(k+c+1)**2,U=(k+c+3)**2-1;
   assert((k+1)*q<=L&&U<=q*q,"band containment");
   stats.bandOrders+=U-L+1;
 }
 return stats;
};
console.log(JSON.stringify(audit(), null, 2));
