const audit = function(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const stats={fields:0,graphs:0,vertices:0,neighborPairs:0,partialDeletes:0,hubDeletes:0,lowerEndpoints:0,upperEndpoints:0};
 for(const [p,f] of [[5,[0]],[7,[0]],[11,[0]],[13,[0]],[17,[0]],[19,[0]],[23,[0]],[3,[1,0]],[5,[2,0]],[7,[1,0]],[3,[1,2,0]]]){
  const d=f.length,q=p**d,mod=x=>((x%p)+p)%p,digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
  const add=(x,y)=>enc(digits(x).map((a,i)=>a+digits(y)[i])),neg=x=>enc(digits(x).map(a=>-a)),sub=(x,y)=>add(x,neg(y));
  const raw=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let j=c.length-1;j>=d;j--)for(let i=0;i<d;i++)c[j-d+i]=mod(c[j-d+i]-c[j]*f[i]);return enc(c.slice(0,d));};
  const table=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>raw(a,b))),mul=(a,b)=>table[a][b],inv=table.map(row=>row.indexOf(1));assert(inv.slice(1).every(x=>x>0),"field");
  const squares=new Set(Array.from({length:q},(_,a)=>mul(a,a))),delta=Array.from({length:q},(_,a)=>a).find(a=>!squares.has(a));assert(delta>0,"nonsquare");
  const pairs=[];for(let a=1;a<q;a++){const b=mul(delta,inv[a]);if(a<b)pairs.push([a,b]);}assert(pairs.length===(q-1)/2,"pairs");
  const beta=x=>sub(neg(delta),x),fixed=Array.from({length:q},(_,a)=>a).find(x=>beta(x)===x),orbits=[];
  for(let x=0;x<q;x++)if(x<beta(x))orbits.push([x,beta(x)]);
  assert(orbits.length===(q-1)/2,"reflection");stats.fields++;
  for(let k=4;k<q;k+=2){if(q>23&&![4,6,q-1,q-3,2*Math.floor(q/4)].includes(k))continue;
   const A=pairs.slice(0,k/2).flat(),abs=A.map(a=>mul(mul(a,a),inv[2]));
   for(let t=0;t<=q-k-1;t++){
    if(q>23&&![0,1,2,q-k-2,q-k-1,Math.floor((q-k-1)/2)].includes(t))continue;
    const T=orbits.slice(0,Math.floor(t/2)).flat();if(t%2)T.push(fixed);
    const W=new Set(T.map(neg)),N=k*q+t+k,adj=Array.from({length:N},()=>new Set());
    const ae=(u,v)=>{assert(u!==v&&!adj[u].has(v),"insert");adj[u].add(v);adj[v].add(u);};
    const de=(u,v)=>{assert(adj[u].delete(v)&&adj[v].delete(u),"delete");};
    for(let i=0;i<k;i++){
     for(let x=0;x<q;x++){let y=sub(mul(A[i],A[i]),x);if(x<y)ae(i*q+x,i*q+y);}
     for(let j=i+1;j<k;j++)for(let x=0;x<q;x++)ae(i*q+x,j*q+sub(mul(A[i],A[j]),x));
    }
    for(let z=0;z<t;z++)for(let i=0;i<k;i++)ae(k*q+z,i*q+neg(T[z]));
    for(let i=0;i<k;i+=2){
     for(const x of W){const y=sub(delta,x);assert(W.has(y),"invariant");de(i*q+x,(i+1)*q+y);stats.partialDeletes++;}
     const h=k*q+t+i,g=h+1;ae(h,i*q+abs[i]);ae(g,(i+1)*q+abs[i+1]);
     let count=0;
     for(let x=0;x<q&&count<k-1;x++){
      const y=sub(delta,x);if(W.has(x)||x===abs[i]||y===abs[i+1])continue;
      assert(!W.has(y),"disjoint");de(i*q+x,(i+1)*q+y);ae(h,i*q+x);ae(g,(i+1)*q+y);count++;stats.hubDeletes++;
     }
     assert(count===k-1,"hub capacity");
    }
    const seen=new Uint8Array(N*N);
    for(let v=0;v<N;v++){
     assert(adj[v].size===k,"degree");const ns=[...adj[v]].sort((a,b)=>a-b);
     for(let i=0;i<k;i++){assert(adj[ns[i]].has(v),"symmetry");for(let j=i+1;j<k;j++){let z=ns[i]*N+ns[j];assert(!seen[z],"C4");seen[z]=1;stats.neighborPairs++;}}
    }
    stats.graphs++;stats.vertices+=N;stats.lowerEndpoints+=Number(t===0);stats.upperEndpoints+=Number(t===q-k-1);
   }
  }
 }
 return stats;
};
console.log(JSON.stringify(audit(),null,2));
