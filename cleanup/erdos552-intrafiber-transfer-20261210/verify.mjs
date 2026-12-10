const audit = function(){
const assert=(x,m)=>{if(!x)throw Error(m)};
const stats={fields:0,graphs:0,full:0,partial:0,newSingletons:0,vertices:0,neighborPairs:0,transfers:0};
const configs=[[5,[0]],[7,[0]],[11,[0]],[13,[0]],[17,[0]],[19,[0]],[3,[1,0]],[5,[2,0]],[7,[1,0]],[2,[1,1,0]],[2,[1,1,0,0]],[2,[1,0,1,0,0]]];
for(const [p,f] of configs){
 const d=f.length,q=p**d,mod=x=>((x%p)+p)%p,digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
 const add=(x,y)=>enc(digits(x).map((a,i)=>a+digits(y)[i])),neg=x=>enc(digits(x).map(a=>-a)),sub=(x,y)=>add(x,neg(y));
 const raw=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let j=c.length-1;j>=d;j--)for(let i=0;i<d;i++)c[j-d+i]=mod(c[j-d+i]-c[j]*f[i]);return enc(c.slice(0,d));};
 const table=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>raw(a,b))),mul=(a,b)=>table[a][b],inv=table.map(row=>row.indexOf(1));assert(inv.slice(1).every(x=>x>0),"field");
 stats.fields++;
 for(let k=4;k<q;k+=2){
  if(q>16&&![4,6,q-1,q-2,q-3,2*Math.floor(q/4)].includes(k))continue;
  const cases=[];
  for(let h=1;h<=q;h++)if(q<=16||[1,2,3,q-1,q].includes(h)){
    // In characteristic two the donor at coordinate zero has no internal pairs.
    // For a full host with all q infinity points, handle one pair by the old
    // paired correction; the rest use transfers to nonzero donors.
    if(p===2&&h===q)continue;
    cases.push({r:q,t:0,h,partial:false});
  }
  if(p===2)for(let r=k+1;r<q;r++)for(let t=0;t<q;t+=2)if(q<=16||[k+1,q-1].includes(r)&&[0,2,q-2].includes(t))cases.push({r,t,h:1,partial:true});
  for(const {r,t,h,partial} of cases){
   let A=Array.from({length:q},(_,a)=>a),T=[],pairs=[];
   if(partial){
    for(let a=2;a<q;a++)if(a<inv[a])pairs.push([a,inv[a]]);
    pairs=pairs.slice(0,k/2);assert(pairs.length===k/2,"pairs");
    A=pairs.flat();
    for(let a=1;A.length<r;a++)if(!A.includes(a))A.push(a);
    for(let x=0;T.length<t;x++)if(x<add(x,1))T.push(x,add(x,1));
   }
   const old=r*q+t,N=old+h,adj=Array.from({length:N},()=>new Set());
   const ae=(u,v)=>{assert(u!==v&&!adj[u].has(v),"insert");adj[u].add(v);adj[v].add(u);};
   const de=(u,v)=>{assert(adj[u].delete(v)&&adj[v].delete(u),"delete");};
   const base=(i,j)=>i!==j&&Math.min(Math.abs(i-j),r-Math.abs(i-j))<=k/2;
   for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)if(base(i,j))for(let x=0;x<q;x++)ae(i*q+x,j*q+sub(mul(A[i],A[j]),x));
   if(partial){
    for(let z=0;z<t;z++)for(const a of pairs.flat())ae(r*q+z,A.indexOf(a)*q+T[z]);
    for(const [a,b] of pairs)for(const x of T)de(A.indexOf(a)*q+x,A.indexOf(b)*q+add(x,1));
   }
   assert(adj.slice(0,old).every(s=>s.size===k),"host");
   let moves=[];
   if(partial){
    outer:for(let j=0;j<r;j++)for(let i=0;i<r;i++)if(base(i,j)&&!pairs.some(([a,b])=>a===A[i]&&b===A[j]||b===A[i]&&a===A[j])){moves=[[i,j]];break outer;}
   }else moves=Array.from({length:h},(_,i)=>[i,(i+1)%r]);
   assert(moves.length===h,"moves");
   for(let m=0;m<h;m++){
    const [i,j]=moves[m],a=A[i],b=A[j],square=mul(b,b),cross=mul(a,b);
    let done=0;
    for(let y=0;y<q&&done<k/2;y++){
     const z=sub(square,y);if(y>=z)continue;
     const u=i*q+sub(cross,y),v=i*q+sub(cross,z),w=j*q+y,x=j*q+z;
     de(u,w);de(v,x);ae(w,x);ae(u,old+m);ae(v,old+m);
     done++;
    }
    assert(done===k/2,"donor pairs");
    stats.transfers++;
   }
   const seen=new Uint8Array(N*N);
   for(let v=0;v<N;v++){assert(adj[v].size===k,"degree");const ns=[...adj[v]].sort((a,b)=>a-b);for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){const z=ns[i]*N+ns[j];assert(!seen[z],"C4");seen[z]=1;stats.neighborPairs++;}}
   stats.graphs++;stats.vertices+=N;stats.partial+=Number(partial);stats.full+=Number(!partial);
   stats.newSingletons+=Number(partial&&r===k+1&&t===0||!partial&&p!==2&&k===q-1&&h===1);
  }
 }
}
return stats;
};
console.log(JSON.stringify(audit(),null,2));
