// Run with node. Exact finite regression: subset enumeration versus independent recursive deletion on the explicitly constructed graft.
function audit() {
  const pc = x => { let c=0; for(;x;x&=x-1)c++; return c; };
  const eachBit = function*(x){while(x){const b=x&-x;x^=b;yield 31-Math.clz32(b);}};
  const triangleFree = adj => {for(let i=0;i<adj.length;i++)for(let j=i+1;j<adj.length;j++)if((adj[i]&(1<<j))&&(adj[i]&adj[j]))return false;return true;};
  const oldRanks = adj => {
    const N=1<<adj.length, ind=new Uint8Array(N), r=new Uint8Array(N);
    ind[0]=1;
    for(let m=1;m<N;m++){const b=m&-m,i=31-Math.clz32(b),rest=m^b;ind[m]=ind[rest]&&!(adj[i]&rest)?1:0;}
    // Independent-subset enumeration, without the deletion recurrence.
    for(let m=0;m<N;m++){for(let t=m;;t=(t-1)&m){if(ind[t])r[m]=Math.max(r[m],pc(t));if(!t)break;}}
    return {ind,r};
  };
  const directRank = adj => {
    const memo=new Map([[0,0]]);
    function solve(m){if(memo.has(m))return memo.get(m);
      const b=m&-m,i=31-Math.clz32(b),rest=m^b;
      const v=Math.max(solve(rest),1+solve(rest&~adj[i]));memo.set(m,v);return v;
    }
    return solve((1<<adj.length)-1);
  };
  const graft = (adj,W,F,P) => {
    const old=[...eachBit(W)], n=old.length, out=Array(n+F.length).fill(0);
    function edge(i,j){out[i]|=1<<j;out[j]|=1<<i;}
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(adj[old[i]]&(1<<old[j]))edge(i,j);
    for(let p=0;p<F.length;p++){for(let i=0;i<n;i++)if(P[p]&(1<<old[i]))edge(i,n+p);for(let q=p+1;q<F.length;q++)if(F[p]&(1<<q))edge(n+p,n+q);}
    return out;
  };
  const M=[0,2,5,8,13,17,22]; // R(3,a+1)-1 for 0<=a<=6.
  const stats={maxN:6,graphs:0,pairGrafts:0,overlapGrafts:0,extremalChecks:0,exactAvoidanceChecks:0,edgeGapChecks:0,genericGrafts:0,genericProfileChecks:0,genericProfileAccepted:0,nontrivialProfileAccepted:0,passed:true};
  const fail=(message,data)=>{throw Error(message+" "+JSON.stringify(data))};
  function pair(adj,full,ranks,Z,A,B,a){
    const W=full^Z, overlap=A&B, W2=W&~overlap;
    const r=a-ranks[W&~A],s=a-ranks[W&~B], F=Array(r+s).fill(0),P=Array.from({length:r+s},(_,i)=>i<r?A&~B:B&~A);
    for(let i=0;i<r;i++)for(let j=r;j<r+s;j++){F[i]|=1<<j;F[j]|=1<<i;}
    const H=graft(adj,W2,F,P), actual=directRank(H);
    const expected=Math.max(ranks[W2],r+ranks[W&~A],s+ranks[W&~B]);
    if(!triangleFree(H)||actual!==expected||actual>a)fail("pair graft",{adj,Z,A,B,r,s,actual,expected});
    if(r+s>pc(Z)+pc(overlap)+M[a]-adj.length)fail("envelope",{adj,Z,A,B,r,s});
    stats.pairGrafts++;if(overlap)stats.overlapGrafts++;
    if(adj.length===M[a]){stats.extremalChecks++;if(r+s>pc(Z)+pc(overlap))fail("extremal",{adj,Z,A,B,r,s});}
  }
  function gadgetAdj(k,kind){
    const F=Array(k).fill(0);
    for(let i=0;i+1<k;i++){F[i]|=1<<(i+1);F[i+1]|=1<<i;}
    if(kind==="cycle"&&k>=4){F[0]|=1<<(k-1);F[k-1]|=1;}
    return F;
  }
  const gadgets=[gadgetAdj(1,"path"),gadgetAdj(2,"path"),gadgetAdj(3,"path"),gadgetAdj(4,"cycle"),gadgetAdj(5,"cycle"),gadgetAdj(5,"path")];
  let seed=0x12345678;
  const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
  for(let n=0;n<=6;n++){
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let mask=0;mask<(1<<edges.length);mask++){
      const adj=Array(n).fill(0);for(let i=0;i<edges.length;i++)if(mask&(1<<i)){const [u,v]=edges[i];adj[u]|=1<<v;adj[v]|=1<<u;}
      if(!triangleFree(adj))continue;
      stats.graphs++;
      const full=(1<<n)-1,{ind,r}=oldRanks(adj),a=r[full];
      if(directRank(adj)!==a)fail("old rank",{adj,a});
      if(n===M[a]){
        for(let A=0;A<=full;A++)if(ind[A]){stats.exactAvoidanceChecks++;if(r[full&~A]!==a)fail("avoidance",{adj,A});}
        for(let Z=0;Z<=full;Z++){
          const W=full^Z;
          for(const u of eachBit(W))for(const v of eachBit(adj[u]&W))if(u<v){
            const d1=a-r[W&~adj[u]],d2=a-r[W&~adj[v]];stats.edgeGapChecks++;
            if(d1+d2>pc(Z))fail("edge extension gaps",{adj,Z,u,v,d1,d2});
          }
        }
      }
      if(n<=5){
        for(let Z=0;Z<=full;Z++){const W=full^Z;for(let A=W;;A=(A-1)&W){if(ind[A])for(let B=W;;B=(B-1)&W){if(ind[B])pair(adj,full,r,Z,A,B,a);if(!B)break;}if(!A)break;}}
      }else{
        // Deterministic fixed-seed coverage of every order-six graph.
        for(let rep=0;rep<48;rep++){
          const Z=rand()&full,W=full^Z, opts=[];for(let A=W;;A=(A-1)&W){if(ind[A])opts.push(A);if(!A)break;}
          pair(adj,full,r,Z,opts[rand()%opts.length],opts[rand()%opts.length],a);
        }
      }
      for(let rep=0;rep<24;rep++){
        const Z=rand()&full,W=full^Z,opts=[];for(let A=W;;A=(A-1)&W){if(ind[A])opts.push(A);if(!A)break;}
        const F=gadgets[rep%gadgets.length],P=[];
        for(let p=0;p<F.length;p++){
          const allowed=opts.filter(A=>P.every((B,q)=>!(F[p]&(1<<q))||!(A&B)));
          P.push(allowed[rand()%allowed.length]);
        }
        const {ind:indK}=oldRanks(F);
        let expected=0,profile=true,nontriv=false;
        for(let J=0;J<(1<<F.length);J++)if(indK[J]){
          let union=0,maxd=0;for(const p of eachBit(J)){union|=P[p];maxd=Math.max(maxd,a-r[W&~P[p]]);}
          expected=Math.max(expected,pc(J)+r[W&~union]);
          if(J){stats.genericProfileChecks++;if(pc(J)>maxd)profile=false;}
        }
        const H=graft(adj,W,F,P),actual=directRank(H);
        if(!triangleFree(H)||actual!==expected)fail("generic rank formula",{adj,Z,F,P,actual,expected});
        if(profile){stats.genericProfileAccepted++;if(actual>a)fail("generic profile",{adj,Z,F,P,actual,a});if(P.some(x=>x!==0)){stats.nontrivialProfileAccepted++;nontriv=true;}if(F.length>pc(Z)+M[a]-n)fail("generic envelope",{adj,Z,F,P});}
        stats.genericGrafts++;
      }
    }
  }
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
