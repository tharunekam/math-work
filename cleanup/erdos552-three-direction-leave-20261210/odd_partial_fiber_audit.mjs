// Exact prime-field graph audit for odd-base partial-fiber construction.
function audit(){
 const C={bases:0,graphs:0,vertices:0,edges:0,repair:0,wedges:0,band:0};
 const check=(x,msg)=>{if(!x)throw Error(msg)};
 const primes=[5,7,11,13,17,19,23];
 for(const q of primes){
  const mod=x=>((x%q)+q)%q;
  const squares=new Set(Array.from({length:q-1},(_,i)=>mod((i+1)**2)));
  const lam=Array.from({length:q-1},(_,i)=>i+1).find(i=>!squares.has(i));
  const inv=a=>Array.from({length:q-1},(_,i)=>i+1).find(b=>mod(a*b)===1);
  const orbits=[];for(let a=1;a<q;a++){const b=mod(lam*inv(a));if(a<b)orbits.push([a,b]);}
  for(let k=4;k<=q-3;k+=2)for(let s=0;s<=k/2-2;s++){
   const l=k+3+2*s;if(l>q)continue;C.bases++;
   const t=k/2, label=Array(l).fill(-1), mate=Array(l).fill(-1);label[0]=0;
   const pair=(a,b)=>{check(mate[a]<0&&mate[b]<0,"overlap");mate[a]=b;mate[b]=a;};
   for(let j=0;j<t;j++){const a=s+2+j,b=a+t;pair(a,b);[label[a],label[b]]=orbits[j];}
   for(let j=1;j<=s+1;j++)pair(j,l-(s+2-j));
   const used=new Set(label);let next=1;for(let a=1;a<l;a++)if(label[a]<0){while(used.has(next))next++;label[a]=next;used.add(next);}
   check(new Set(label).size===l,"labels");
   const base=(a,b)=>a!==b&&(Math.min(Math.abs(a-b),l-Math.abs(a-b))>s+1||(Math.min(a,b)>0&&Math.min(a,b)%2===1&&Math.abs(a-b)===1));
   for(let a=0;a<l;a++){check(Array.from({length:l},(_,b)=>b).filter(b=>base(a,b)).length===(a===0?k:k+1),"base degree");if(a)check(base(a,mate[a]),"matching edge");}
   const reflection=[];for(let x=0;x<q;x++){const y=mod(-lam-x);if(x<y)reflection.push([x,y]);}
   const fixed=Array.from({length:q},(_,x)=>x).find(x=>mod(-lam-x)===x);
   for(let r=0;r<=q;r++){
    const S=new Set(reflection.slice(0,Math.floor(r/2)).flat());if(r%2)S.add(fixed);check(S.size===r,"fiber size");
    const adj=Array.from({length:l*q},()=>new Set()),alive=i=>i>=q||S.has(i);
    for(let a=0;a<l;a++)for(let b=a+1;b<l;b++)if(base(a,b))for(let x=0;x<q;x++){const i=a*q+x,j=b*q+mod(label[a]*label[b]-x);if(alive(i)&&alive(j)){adj[i].add(j);adj[j].add(i);}}
    for(let a=1;a<l;a++)if(a<mate[a])for(let x=0;x<q;x++){
      const b=mate[a],i=a*q+x,j=b*q+mod(label[a]*label[b]-x);
      if(adj[i].size===k+1){check(adj[j].size===k+1&&adj[i].has(j),"repair");adj[i].delete(j);adj[j].delete(i);C.repair++;}
    }
    let v=0;const seen=new Set();for(let i=0;i<adj.length;i++)if(alive(i)){v++;check(adj[i].size===k,"degree");C.edges+=adj[i].size;const A=[...adj[i]];for(let a=0;a<A.length;a++)for(let b=a+1;b<A.length;b++){const h=Math.min(A[a],A[b])*adj.length+Math.max(A[a],A[b]);check(!seen.has(h),"C4");seen.add(h);C.wedges++;}}
    check(v===(l-1)*q+r,"order");C.vertices+=v;C.graphs++;
   }
  }
 }
 C.edges/=2;
 for(let c=2;c<=100;c++)for(let k=2*Math.max(4,c+2);k<=1000;k+=2){const Q=k+2*c+1;if(Q>2*k-1)continue;const L=(k+c+1)**2,U=(k+c+3)**2;check((k+1)*Q<=L&&U<=Q*Q,"band inclusion");C.band++;}
 return C;
}
console.log(JSON.stringify(audit(),null,2));
