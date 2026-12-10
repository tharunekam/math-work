// Exact finite field regression of the infinity-fiber construction.
const audit = function audit(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const stats={fields:0,graphs:0,specialOne:0,vertices:0,edges:0,neighborPairs:0,deletedEdges:0,addedInfinity:0,oddOrders:0};
 const configs=[[5,[0]],[7,[0]],[11,[0]],[13,[0]],[17,[0]],[19,[0]],[23,[0]],[29,[0]],[31,[0]],[3,[1,0]],[5,[2,0]],[3,[1,2,0]],[2,[1,1,0]],[2,[1,1,0,0]],[2,[1,0,1,0,0]]];
 for(const [p,f] of configs){
  const d=f.length,q=p**d,mod=x=>((x%p)+p)%p;
  const digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p);
  const enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
  const addRaw=(x,y)=>enc(digits(x).map((a,i)=>a+digits(y)[i]));
  const neg=x=>enc(digits(x).map(a=>-a));
  const mulRaw=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let j=c.length-1;j>=d;j--)for(let i=0;i<d;i++)c[j-d+i]=mod(c[j-d+i]-c[j]*f[i]);return enc(c.slice(0,d));};
  const addTable=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>addRaw(a,b)));
  const mulTable=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>mulRaw(a,b)));
  const add=(a,b)=>addTable[a][b],mul=(a,b)=>mulTable[a][b],sub=(a,b)=>add(a,neg(b));
  const inv=Array(q).fill(0);for(let a=1;a<q;a++){inv[a]=mulTable[a].indexOf(1);assert(inv[a]>0,"field inverse");}
  stats.fields++;
  for(let k=4;k<q;k+=2){
   if(q>19&&![4,q-1,q-2,q-3,2*Math.floor(q/4)].includes(k))continue;
   for(let t=0;t<=q;t++){
    if(p===2&&t%2)continue;
    if(t===1&&k>q-3)continue;
    if(q>19&&![0,1,2,3,4,q-2,q-1,q].includes(t))continue;
    let A=Array.from({length:q},(_,a)=>a),N=q*q+t,old=q*q,partial=false;
    let T=[],pair=[],delta=0;
    if(t===1){
     partial=true;old=q*q-1;
     const squares=new Set(Array.from({length:q-1},(_,i)=>mul(i+1,i+1)));
     delta=Array.from({length:q-1},(_,i)=>i+1).find(a=>!squares.has(a));assert(delta>0,"nonsquare");
     for(let a=1;a<q;a++){const c=mul(delta,inv[a]);if(a<c)pair.push([a,c]);}
     const selected=pair.slice(0,k/2).flat(),set=new Set(selected);
     A=selected.concat(Array.from({length:q-1},(_,i)=>i+1).filter(a=>!set.has(a)));
     const fixed=mul(neg(delta),inv[add(1,1)]);
     T=Array.from({length:q},(_,b)=>b).filter(b=>b!==fixed);
     assert(A.length===q-1&&T.length===q-1,"partial layout");
    }
    const adj=Array.from({length:N},()=>new Set());
    const insert=(a,b)=>{assert(a!==b&&!adj[a].has(b),"duplicate edge");adj[a].add(b);adj[b].add(a);};
    const remove=(a,b)=>{assert(adj[a].delete(b)&&adj[b].delete(a),"missing correction");stats.deletedEdges++;};
    const r=A.length;
    for(let a=0;a<r;a++)for(let c=a+1;c<r;c++)if(Math.min(c-a,r-c+a)<=k/2)for(let b=0;b<q;b++)insert(a*q+b,c*q+sub(mul(A[a],A[c]),b));
    if(partial){
     for(let j=0;j<T.length;j++)for(let a=0;a<k;a++)insert(r*q+j,a*q+neg(T[j]));
     for(let a=0;a<k;a++)for(const b of T){
      const c=A.indexOf(mul(delta,inv[A[a]])),u=a*q+neg(b),v=c*q+add(delta,b);
      assert(c>=0&&c<k&&u!==v,"partial correction");
      if(u<v)remove(u,v);
     }
    }
    for(let a=0;a<old;a++)assert(adj[a].size===k,"base regularity");
    const groups=[];
    if(partial)groups.push([r-2,r-1]);
    else {
     let start=0;
     if(t%2){groups.push([0,1,2]);start=3;}
     for(let a=start;a<t;a+=2)groups.push([a,a+1]);
    }
    let inf=old;
    for(const g of groups){
     const hubs=g.map(()=>inf++);
     const used=g.map(()=>new Set());
     const correct=(i,j,b,c)=>{
      const a=g[i],e=g[j],u=a*q+b,v=e*q+c;
      assert(!used[i].has(b)&&!used[j].has(c),"matching conflict");
      used[i].add(b);used[j].add(c);
      remove(u,v);insert(u,hubs[i]);insert(v,hubs[j]);
     };
     if(g.length===2){
      const prod=mul(A[g[0]],A[g[1]]);
      for(let b=0;b<k;b++)correct(0,1,b,sub(prod,b));
     }else{
      assert(p!==2&&g.length===3,"triple needs odd field");
      const [a,b,c]=g.map(i=>A[i]),ab=mul(a,b),bc=mul(b,c),ca=mul(c,a);
      const centers=[mul(sub(add(ab,ca),bc),inv[add(1,1)]),mul(sub(add(ab,bc),ca),inv[add(1,1)]),mul(sub(add(bc,ca),ab),inv[add(1,1)])];
      const S=[];for(let x=1;x<q;x++)if(x<neg(x))S.push(x);
      assert(S.length===(q-1)/2,"negative orbits");
      for(let i=0;i<3;i++)for(const x of S.slice(0,k/2)){
       const j=(i+1)%3;correct(i,j,add(centers[i],x),sub(centers[j],x));
      }
     }
     assert(used.every(s=>s.size===k),"hub degree");
    }
    assert(inf===N,"vertex count");
    const seen=new Uint8Array(N*N);let degreeSum=0;
    for(let v=0;v<N;v++){
     assert(adj[v].size===k,"final degree");
     degreeSum+=adj[v].size;
     const ns=[...adj[v]].sort((a,b)=>a-b);
     for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){const z=ns[i]*N+ns[j];assert(!seen[z],"four cycle");seen[z]=1;stats.neighborPairs++;}
    }
    assert(degreeSum===N*k,"edge count");
    stats.graphs++;stats.specialOne+=Number(partial);stats.vertices+=N;stats.edges+=degreeSum/2;stats.addedInfinity+=N-old;stats.oddOrders+=N%2;
   }
  }
 }
 return stats;
};
console.log(JSON.stringify(audit(),null,2));
