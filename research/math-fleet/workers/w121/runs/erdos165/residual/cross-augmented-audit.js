function audit(){
  const pop=m=>{let k=0;while(m){m&=m-1;k++}return k};
  const bits=function*(m){while(m){let v=m&-m;yield 31-Math.clz32(v);m^=v}};
  const subs=function*(m){for(let s=m;;s=(s-1)&m){yield s;if(!s)break}};
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const out={graphs:0,independentSplitSets:0,edgewiseSignings:0,matchingCutComparisons:0,augmentedRankComparisons:0,ordinaryZeroWitnessChecks:0,strictEdgewiseImprovement:0,globalColorings:0,globalRankComparisons:0,traceEquivalences:0,singletonChecks:0,oversizedInstances:0,robustPunctureChecks:0,strictGlobalZeroCases:0,example:null,passed:false};
  const M=[0,2,5,8,13,17,22];
  function graph(n,g){
    const full=(1<<n)-1, adj=Array(n).fill(0), edges=[];
    let idx=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,idx++)if(g>>idx&1){
      if(adj[i]&adj[j])return;
      adj[i]|=1<<j;adj[j]|=1<<i;edges.push([i,j])
    }
    const ind=Array(1<<n).fill(false);ind[0]=true;
    let a=0;
    for(let s=1;s<=full;s++){let v=31-Math.clz32(s&-s),r=s^(1<<v);ind[s]=ind[r]&&!(adj[v]&r);if(ind[s])a=Math.max(a,pop(s))}
    out.graphs++;
    for(let X=1;X<=full;X++)if(ind[X]){
      const O=full^X,k=pop(X);
      if(!O)continue;
      out.independentSplitSets++;
      const xlist=[...bits(X)],olist=[...bits(O)],ulist=[...subs(O)].filter(u=>ind[u]);
      const signed=[];
      for(const x of xlist)for(const u of bits(adj[x]&O))signed.push([x,u]);
      const traces=new Set(),zeroCandidates=[];
      for(const U of ulist){
        const p=a+1-pop(U);
        if(p<1||p>k)continue;
        for(const P of subs(X))if(pop(P)===p){
          let T=0;
          for(const u of bits(U))if(adj[u]&P)T|=1<<u;
          assert(T!==0,"empty trace");
          traces.add(T);
          if([...bits(P)].every(x=>pop(adj[x]&U)<=1))zeroCandidates.push(U);
        }
      }
      for(const v of olist){
        let cond=false;
        for(let I=0;I<=full;I++)if(ind[I]&&pop(I)===a&&!(I>>v&1)){
          let N=adj[v]&I;
          if(N&&!(N&~X)){cond=true;break}
        }
        assert(cond===traces.has(1<<v),"singleton characterization");
        out.singletonChecks++
      }
      const minTrace=[...traces].filter(t=>![...traces].some(s=>s!==t&&(s&t)===s));
      const b=n+k-M[a];if(b>0)out.oversizedInstances++;
      const live=olist.reduce((m,u)=>m|(1<<(2*u)),0)|xlist.reduce((m,x)=>m|(3<<(2*x)),0);
      const punctures=n<=4?[...subs(O)]:[0];
      function pools(t){let p=Array(2*n).fill(0);for(let i=0;i<signed.length;i++){let [x,u]=signed[i];p[2*x+((t>>i)&1)]|=1<<u}return p}
      function adjBuild(p,augment){
        let A=Array(2*n).fill(0);
        const edge=(v,w)=>{A[v]|=1<<w;A[w]|=1<<v};
        for(const u of olist)for(const v of bits(adj[u]&O))if(u<v)edge(2*u,2*v);
        for(const x of xlist)for(let i=0;i<2;i++)for(const u of bits(p[2*x+i]))edge(2*x+i,2*u);
        for(const x of xlist)for(const y of xlist)if(x===y||(augment&&!(p[2*x]&p[2*y+1])))edge(2*x,2*y+1);
        return A
      }
      function ranker(A){
        let cache=new Map([[0,0]]);
        return function r(s){if(cache.has(s))return cache.get(s);let v=31-Math.clz32(s&-s),rem=s^(1<<v);let a=Math.max(r(rem),1+r(rem&~A[v]));cache.set(s,a);return a}
      }
      function deletedMask(Y){let D=0;for(const y of bits(Y))D|=1<<(2*y);return D}
      function profile(p,U){
        let L=0,R=0;
        for(const x of xlist){if(!(p[2*x]&U))L|=1<<x;if(!(p[2*x+1]&U))R|=1<<x}
        let nbr=Array(n).fill(0);
        for(const x of bits(L))for(const y of bits(R))if(!(p[2*x]&p[2*y+1]))nbr[x]|=1<<y;
        let def=0;
        for(const P of subs(L)){
          let N=0;for(const x of bits(P))N|=nbr[x];
          def=Math.max(def,pop(P)-pop(N))
        }
        const match=Array(n).fill(-1);
        function augment(x,seen){
          for(const y of bits(nbr[x]))if(!seen.has(y)){seen.add(y);if(match[y]===-1||augment(match[y],seen)){match[y]=x;return true}}
          return false
        }
        let nu=0;for(const x of bits(L))if(augment(x,new Set()))nu++;
        assert(pop(R)+def===pop(L)+pop(R)-nu,"matching/cut");
        out.matchingCutComparisons++;
        return pop(U)+pop(R)+def
      }
      for(let t=0;t<(1<<signed.length);t++){
        out.edgewiseSignings++;
        let p=pools(t),A=adjBuild(p,true),r=ranker(A),ro=ranker(adjBuild(p,false));
        for(const v of bits(live))for(const w of bits(A[v]))assert(!(A[v]&A[w]),"aug triangle");
        for(const Y of punctures){
          let actual=r(live&~deletedMask(Y)),byProfile=0;
          for(const U of ulist)if(!(U&Y))byProfile=Math.max(byProfile,profile(p,U));
          assert(actual===byProfile,"edgewise rank");
          out.augmentedRankComparisons++;
          if(!Y){
            let plain=ro(live);
            assert(actual<=plain,"augmentation monotonicity");
            if(actual<plain)out.strictEdgewiseImprovement++;
            if(zeroCandidates.length){assert(plain>a,"zero witness");out.ordinaryZeroWitnessChecks++}
          }
        }
      }
      for(const C of subs(O)){
        out.globalColorings++;
        let t=0;for(let i=0;i<signed.length;i++)if(C>>signed[i][1]&1)t|=1<<i;
        const p=pools(t),r=ranker(adjBuild(p,true));
        let safeGlobal=false;
        for(const Y of subs(O)){
          let actual=r(live&~deletedMask(Y)),byProfile=0;
          for(const U of ulist)if(!(U&Y))for(let col=0;col<2;col++){
            const Uc=U&(col?C:(O^C));let N=0;
            for(const u of bits(Uc))N|=adj[u]&X;
            byProfile=Math.max(byProfile,pop(U)+k-pop(N))
          }
          assert(actual===byProfile,"global rank");
          out.globalRankComparisons++;
          let witness=false;
          for(const U of ulist)if(!(U&Y)){
            let needed=a+1-pop(U);
            if(needed<1||needed>k)continue;
            for(const P of subs(X))if(pop(P)===needed){
              let T=0;for(const u of bits(U))if(adj[u]&P)T|=1<<u;
              if(!(T&C)||!(T&(O^C)))witness=true
            }
          }
          assert(witness===(actual>a),"trace equivalence");
          out.traceEquivalences++;
          if(b>0&&pop(Y)<b){
            assert(minTrace.some(T=>!(T&Y)&&(!(T&C)||!(T&(O^C)))),"robust trace");
            out.robustPunctureChecks++;
          }
          if(!Y)safeGlobal=!witness;
        }
        if(safeGlobal&&zeroCandidates.length)out.strictGlobalZeroCases++;
        if(n===5&&X===9&&C===16&&edges.map(x=>x.join(",")).join(";")==="0,2;0,4;1,2;1,3"){
          out.example={edges,a,X,C,traces:[...traces].sort((a,b)=>a-b),zeroWitnesses:zeroCandidates.length,augmentedRank:r(live),ordinaryAllSigningsUnsafe:zeroCandidates.length>0};
        }
      }
    }
  }
  for(let n=1;n<=5;n++)for(let g=0;g<1<<(n*(n-1)/2);g++)graph(n,g);
  assert(out.example?.augmentedRank===3&&out.example?.ordinaryAllSigningsUnsafe,"strict example");
  out.passed=true;return out
}
console.log(JSON.stringify(audit(),null,2))
