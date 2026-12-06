'use strict';
function audit() {
  const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
  const bits=x=>{const a=[];for(;x;x&=x-1)a.push(31-Math.clz32(x&-x));return a};
  const subs=x=>{const a=[];for(let y=x;;y=(y-1)&x){a.push(y);if(!y)break}return a};
  const par=x=>pop(x)&1;
  const choose=(n,k)=>{if(k<0||n<k)return 0;let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return Math.round(z)};
  const adjOf=(n,e)=>{const adj=Array(n).fill(0);for(const [u,v] of e){adj[u]|=1<<v;adj[v]|=1<<u}return adj};
  const tf=(adj,e)=>e.every(([u,v])=>!(adj[u]&adj[v]));
  const indep=(adj,W)=>bits(W).every(v=>!(adj[v]&W));
  const ranker=adj=>{const memo=new Int8Array(1<<adj.length);memo.fill(-1);memo[0]=0;function r(W){if(memo[W]>=0)return memo[W];const v=31-Math.clz32(W&-W),R=W^(1<<v);return memo[W]=Math.max(r(R),1+r(R&~adj[v]))}return r};
  const minHit=(sets,O)=>{let ans=pop(O)+1;for(const y of subs(O))if(pop(y)<ans&&sets.every(S=>S&y))ans=pop(y);return ans};
  const M=[0,2,5,8,13,17,22,27];
  const stats={graphs:0,splitInstances:0,signings:0,actualRankComparisons:0,supportSurvivalChecks:0,weightedClassChecks:0,residualMultiplicityChecks:0,nonemptySupportSigningsWithBudgetTwo:0,conditionalFiberChecks:0,mixedCountChecks:0,oversizedInstances:0,oversizedInstancesWithoutEmptySupport:0,rankExtremalGraphs:0,zeroClassPuncturableOversized:0,mixedPositiveBudgetChecks:0,strictAbstractExample:false};
  function assert(x,msg){if(!x)throw Error(msg)}
  function graph(n,edges,Xs){
    const adj=adjOf(n,edges),full=(1<<n)-1;
    if(!tf(adj,edges))return;
    const a=ranker(adj)(full);stats.graphs++;
    if(n===M[a])stats.rankExtremalGraphs++;
    for(const X of Xs){
      if(!X)continue;stats.splitInstances++;
      const O=full^X,m=pop(O),x=pop(X),budget=x-(M[a]-n);
      if(budget>0)stats.oversizedInstances++;
      const E=edges.filter(([u,v])=>X&((1<<u)|(1<<v)));
      if(E.length>13)throw Error("audit limit");
      const nsign=1<<E.length,emap=new Map(E.map(([u,v],i)=>[`${u},${v}`,i]));
      const classes=new Map();
      for(const W of subs(full)){
        if(pop(W)!==a+1||!indep(adj,W&O))continue;
        let eMask=0;
        E.forEach(([u,v],i)=>{if((W&(1<<u))&&(W&(1<<v)))eMask|=1<<i});
        const vectors=[];
        for(const c of subs(eMask)){
          let odd=0;for(const i of bits(c)){const [u,v]=E[i];odd^=(1<<u)|(1<<v)}
          if(!(odd&X))vectors.push(c);
        }
        vectors.sort((a,b)=>a-b);
        const key=vectors.join(",");
        if(!classes.has(key)){
          const used=vectors.reduce((acc,v)=>acc|v,0);
          let S=0;for(const i of bits(used)){const [u,v]=E[i];S|=(1<<u)|(1<<v)}
          classes.set(key,{vectors,set:new Set(vectors),S:S&O,W:[]});
        }
        classes.get(key).W.push(W&O);
      }
      const F=[...classes.values()];
      for(const C of F) C.q=minHit(C.W,O);
      const minF=F.filter(C=>!F.some(D=>D.vectors.length<C.vectors.length&&D.vectors.every(v=>C.set.has(v))));
      if(budget>0&&minF.every(C=>C.S))stats.oversizedInstancesWithoutEmptySupport++;
      const zero=F.find(C=>C.vectors.length===1);
      if(budget>0&&zero&&zero.q<=m&&zero.q<budget)stats.zeroClassPuncturableOversized++;
      const groups=new Map(),intF=minF.filter(C=>!C.S);
      let B=new Set([0]);for(const C of intF){const next=new Set();for(const u of B)for(const v of C.vectors)next.add(u^v);B=next}
      const Bv=[...B].sort((a,b)=>a-b);
      const base=Array.from({length:n},(_,i)=>[i,0]).concat(bits(X).map(i=>[i,1]));
      const sf=(1<<base.length)-1,ys=subs(O);
      for(let t=0;t<nsign;t++){
        stats.signings++;
        const admits=C=>C.vectors.every(v=>!par(v&t));
        const admitted=F.filter(admits),mins=minF.filter(admits);
        const es=[];
        for(let i=0;i<base.length;i++)for(let j=i+1;j<base.length;j++){
          const [u,l]=base[i],[v,k]=base[j];
          if(u===v){es.push([i,j]);continue}
          if(!(adj[u]&(1<<v)))continue;
          if(!(X&((1<<u)|(1<<v))))es.push([i,j]);
          else {
            const ei=emap.get(`${Math.min(u,v)},${Math.max(u,v)}`);
            if((l^k)!==((t>>ei)&1))es.push([i,j]);
          }
        }
        const ar=ranker(adjOf(base.length,es));
        let delta=m+1;
        for(const Y of ys){
          const actual=ar(sf^Y)>a,byCycle=admitted.some(C=>C.W.some(W=>!(W&Y)));
          assert(actual===byCycle,`rank mismatch n=${n} X=${X} t=${t} Y=${Y}`);stats.actualRankComparisons++;
          if(!actual)delta=Math.min(delta,pop(Y));
          if(actual){assert(mins.some(C=>!(C.S&Y)),"support failure");stats.supportSurvivalChecks++}
        }
        if(budget>0)assert(delta>=Math.min(budget,m+1),"oversized budget");
        assert(admitted.reduce((s,C)=>s+C.q,0)>=delta,"weighted class failure");stats.weightedClassChecks++;
        if(mins.every(C=>C.S)){
          if(delta>=2)stats.nonemptySupportSigningsWithBudgetTwo++;
          for(const Y of ys)if(pop(Y)<delta){
            assert(mins.filter(C=>!(C.S&Y)).length>=delta-pop(Y),"multiplicity failure");stats.residualMultiplicityChecks++;
          }
          for(const refined of [false,true]){
            let BB=B;
            if(refined){
              BB=new Set(B);
              for(let i=1;i<E.length;i++){const next=new Set(BB);for(const v of BB)next.add(v^(1<<i));BB=next}
            }
            const bv=[...BB].sort((a,b)=>a-b);
            const key=String(refined)+":"+bv.map(v=>par(t&v)).join("");
            if(!groups.has(key))groups.set(key,{t,delta,signs:[],BB});
            const g=groups.get(key);g.delta=Math.min(g.delta,delta);g.signs.push({t,mins});
          }
        }
      }
      for(const g of groups.values()){
        const yMax=m,BB=g.BB;
        const predicted= new Map();
        for(const C of minF.filter(C=>C.S)){
          let quotient=new Set();for(const u of BB)for(const v of C.vectors)quotient.add(u^v);
          const compatible=C.vectors.filter(v=>BB.has(v)).every(v=>!par(g.t&v));
          const p=compatible?g.signs.length*BB.size/quotient.size:0;
          const count=g.signs.filter(s=>s.mins.includes(C)).length;
          assert(count===p,"fiber cardinal mismatch");stats.conditionalFiberChecks++;
          predicted.set(C,p);
        }
        for(let y=0;y<=yMax;y++){
          const Y=ys.filter(Y=>pop(Y)===y);
          const sum=g.signs.reduce((z,s)=>z+Y.reduce((w,Y)=>w+s.mins.filter(C=>!(C.S&Y)).length,0),0);
          const rhs=[...predicted].reduce((z,[C,p])=>z+p*choose(m-pop(C.S),y),0);
          assert(sum===rhs,"mixed count identity mismatch");stats.mixedCountChecks++;
          if(y<g.delta){assert(sum>=g.signs.length*choose(m,y)*(g.delta-y),"mixed count inequality mismatch");stats.mixedPositiveBudgetChecks++;}
        }
      }
    }
  }
  for(let n=1;n<=5;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    const Xs=Array.from({length:(1<<n)-1},(_,i)=>i+1);
    for(let mask=0;mask<(1<<pairs.length);mask++)graph(n,pairs.filter((_,i)=>mask&(1<<i)),Xs);
  }
  const k33=[];for(let i=0;i<3;i++)for(let j=3;j<6;j++)k33.push([i,j]);graph(6,k33,[1,3,7,9,27]);
  const m8=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)if([1,4,7].includes(j-i))m8.push([i,j]);graph(8,m8,[1,3,5,17,21,7]);
  const r13=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)if([1,5,8,12].includes(j-i))r13.push([i,j]);graph(13,r13,[1,3,5]);
  const lines=[1,2,3];const counts=[0,1,2,3].map(f=>lines.filter(v=>!par(v&f)).length);
  assert(counts[0]===3&&counts.slice(1).every(x=>x===1),"strict example");stats.strictAbstractExample=true;
  return {...stats,passed:true,scope:"Exhaustive labelled nonempty triangle-free graphs through order 5; targeted K3,3, C8 plus opposite matching, and 13-vertex circulant. Direct split-graph independence deletion recursion versus original-graph cycle-space enumeration. All exterior punctures and signings for the selected X. Tests general finite inequalities with actual minimum deletion budget, including refined affine fibers; capped infinite class transversals are not treated as finite punctures; no asymptotic or novelty claim."}
}
console.log(JSON.stringify(audit(),null,2));
