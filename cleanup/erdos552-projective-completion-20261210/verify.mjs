const audit = function(){
const assert=(x,m)=>{if(!x)throw Error(m)};
const stats={fields:0,graphs:0,partialOdd:0,fullOdd:0,projective:0,vertices:0,neighborPairs:0};
const configs=[[5,[0]],[7,[0]],[11,[0]],[13,[0]],[3,[1,0]],[5,[2,0]],[2,[1,1,0]],[2,[1,1,0,0]],[2,[1,0,1,0,0]]];
for(const [p,f] of configs){
 const d=f.length,q=p**d,mod=x=>((x%p)+p)%p, digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
 const add=(x,y)=>enc(digits(x).map((a,i)=>a+digits(y)[i])),neg=x=>enc(digits(x).map(a=>-a)),sub=(x,y)=>add(x,neg(y));
 const raw=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let j=c.length-1;j>=d;j--)for(let i=0;i<d;i++)c[j-d+i]=mod(c[j-d+i]-c[j]*f[i]);return enc(c.slice(0,d));};
 const table=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>raw(a,b))),mul=(a,b)=>table[a][b],inv=table.map(row=>row.indexOf(1));assert(inv.slice(1).every(x=>x>0),"field");
 stats.fields++;
 for(let k=4;k<q;k+=2){
  if(q>16&&![4,6,q-1,q-2,q-3,2*Math.floor(q/4)].includes(k))continue;
  const cases=[];
  if(p===2){
    for(let r=k+1;r<q;r++)for(let t=0;t<q;t+=2)if(q<=16||[k+1,q-1].includes(r)&&[0,2,q-2].includes(t))cases.push({r,t,h:3,partial:true,apex:false});
    for(let h=3;h<=q;h+=2)cases.push({r:q,t:0,h,partial:false,apex:false});
  }
  cases.push({r:q,t:0,h:q,partial:false,apex:true});
  for(const {r,t,h,partial,apex} of cases){
   let A=Array.from({length:q},(_,a)=>a),T=[],pairs=[],groups=[];
   if(partial){
    for(let a=2;a<q;a++)if(a<inv[a])pairs.push([a,inv[a]]);
    pairs=pairs.slice(0,k/2);
    let [aa,ap]=pairs[0], [bb,bp]=pairs[1];if(add(add(aa,bb),mul(aa,bb))===0)[bb,bp]=[bp,bb];
    assert(add(add(aa,bb),mul(aa,bb))!==0,"triple defect");
    A=[ap,aa,1,bb,bp,...pairs.slice(2).flat()];
    for(let a=1;A.length<r;a++)if(!A.includes(a))A.push(a);
    for(let x=0;T.length<t;x++)if(x<add(x,1))T.push(x,add(x,1));
    groups=[[1,2,3]];
   }else{
    let start=0;if(h%2){groups.push([0,1,2]);start=3;}
    for(let i=start;i<h;i+=2)groups.push([i,i+1]);
   }
   const old=r*q+t,N=old+h+Number(apex),adj=Array.from({length:N},()=>new Set());
   const addEdge=(u,v)=>{assert(u!==v&&!adj[u].has(v),"insert");adj[u].add(v);adj[v].add(u);};
   const delEdge=(u,v)=>{assert(adj[u].delete(v)&&adj[v].delete(u),"delete");};
   for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)if(Math.min(j-i,r-j+i)<=k/2)for(let x=0;x<q;x++)addEdge(i*q+x,j*q+sub(mul(A[i],A[j]),x));
   if(partial){
    for(let z=0;z<t;z++)for(const a of pairs.flat())addEdge(r*q+z,A.indexOf(a)*q+T[z]);
    for(const [a,b] of pairs)for(const x of T)delEdge(A.indexOf(a)*q+x,A.indexOf(b)*q+add(x,1));
   }
   assert(adj.slice(0,old).every(s=>s.size===k),"host");
   let hi=old;const restorations=[];
   for(const g of groups){
    const hubs=g.map(()=>hi++),used=g.map(()=>new Set());let first=null;
    const correct=(i,j,x,y)=>{
     assert(!used[i].has(x)&&!used[j].has(y),"matching");
     used[i].add(x);used[j].add(y);const u=g[i]*q+x,v=g[j]*q+y;
     delEdge(u,v);addEdge(u,hubs[i]);addEdge(v,hubs[j]);
     if(first===null)first=[u,v,hubs[i],hubs[j]];
    };
    if(g.length===2){for(let x=0;x<k;x++)correct(0,1,x,sub(mul(A[g[0]],A[g[1]]),x));}
    else {
     const [a,b,c]=g.map(i=>A[i]),ab=mul(a,b),bc=mul(b,c),ca=mul(c,a);
     if(p===2){
      const delta=add(add(ab,bc),ca);assert(delta!==0,"delta");
      const S=[];for(let x=0;x<q;x++)if(x<add(x,delta))S.push(x);
      for(const x of S.slice(0,k/2)){
       correct(0,1,x,add(ab,x));
       correct(1,2,add(add(ab,delta),x),add(ca,x));
       correct(2,0,add(add(ca,delta),x),add(delta,x));
      }
     }else{
      const centers=[mul(sub(add(ab,ca),bc),inv[add(1,1)]),mul(sub(add(ab,bc),ca),inv[add(1,1)]),mul(sub(add(bc,ca),ab),inv[add(1,1)])];
      const S=[];for(let x=1;x<q;x++)if(x<neg(x))S.push(x);
      for(let i=0;i<3;i++)for(const x of S.slice(0,k/2))correct(i,(i+1)%3,add(centers[i],x),sub(centers[(i+1)%3],x));
     }
    }
    assert(used.every(s=>s.size===k),"hub");restorations.push(first);
   }
   assert(hi===old+h,"count");
   if(apex){assert(restorations.length>=k/2,"pairs");for(const [u,v,i,j] of restorations.slice(0,k/2)){delEdge(u,i);delEdge(v,j);addEdge(u,v);addEdge(i,hi);addEdge(j,hi);}}
   const seen=new Uint8Array(N*N);
   for(let v=0;v<N;v++){assert(adj[v].size===k,"degree");const ns=[...adj[v]].sort((a,b)=>a-b);for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){const z=ns[i]*N+ns[j];assert(!seen[z],"C4");seen[z]=1;stats.neighborPairs++;}}
   stats.graphs++;stats.vertices+=N;stats.partialOdd+=Number(partial);stats.fullOdd+=Number(!partial&&!apex);stats.projective+=Number(apex);
  }
 }
}
return stats;
};
console.log(JSON.stringify(audit(),null,2));
