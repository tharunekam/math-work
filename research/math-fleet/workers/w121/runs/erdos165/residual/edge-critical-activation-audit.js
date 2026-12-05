// Exhaustive edge-critical triangle-free graph audit. Edge-deletion rank, singleton support and forced matching are tested independently.
function auditCritical(){
  const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
  const bits=function*(m){while(m){const b=m&-m;m^=b;yield 31-Math.clz32(b);}};
  const ind=(adj,m)=>{for(const x of bits(m))if(adj[x]&m)return false;return true;};
  const rank=(adj,m)=>{let a=0;for(let J=m;;J=(J-1)&m){if(ind(adj,J))a=Math.max(a,pop(J));if(!J)break;}return a;};
  const tri=adj=>adj.every((m,i)=>[...bits(m)].every(j=>!(m&adj[j])));
  const forced=(adj,S,I,x,u)=>{
    if(!(I&(1<<x))||!(S&(1<<u))||!(adj[x]&(1<<u))||(S&(1<<x))||(I&(1<<u)))return false;
    const outside=[...bits((I&~S)&~(1<<x))],targets=(S&~I)&~(1<<u);
    function go(i,avail){if(i===outside.length)return true;for(const j of bits(adj[outside[i]]&avail))if(go(i+1,avail&~(1<<j)))return true;return false;}
    return go(0,targets);
  };
  const out={maxN:6,triangleFreeGraphs:0,edgeCriticalGraphs:0,criticalEdges:0,maximumSets:0,forcedActivationChecks:0,uniqueNeighborWitnessChecks:0,swapIncidenceChecks:0,disconnectedReconfigurationGraphs:0,firstDisconnected:null,passed:true};
  for(let n=0;n<=6;n++){
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    const full=(1<<n)-1;
    for(let mask=0;mask<(1<<edges.length);mask++){
      const adj=Array(n).fill(0),used=[];for(let i=0;i<edges.length;i++)if(mask&(1<<i)){const [u,v]=edges[i];adj[u]|=1<<v;adj[v]|=1<<u;used.push([u,v]);}
      if(!tri(adj))continue;out.triangleFreeGraphs++;
      const a=rank(adj,full);
      let critical=true;
      for(const [u,v] of used){const H=adj.slice();H[u]^=1<<v;H[v]^=1<<u;if(rank(H,full)!==a+1){critical=false;break;}}
      if(!critical)continue;
      out.edgeCriticalGraphs++;out.criticalEdges+=used.length;
      const maxima=[];for(let S=0;S<=full;S++)if(pop(S)===a&&ind(adj,S))maxima.push(S);
      out.maximumSets+=maxima.length;
      let directed=0;
      const network=new Map(maxima.map(S=>[S,[]]));
      for(const S of maxima){
        let swaps=0;const targets=new Set();
        for(const u of bits(S))for(const x of bits(adj[u]&~S)){
          if(!maxima.some(I=>forced(adj,S,I,x,u)))throw Error("inactive edge");
          out.forcedActivationChecks++;
          if(!maxima.some(I=>(I&(1<<x))&&(adj[u]&I)===(1<<x)))throw Error("missing singleton support witness");
          out.uniqueNeighborWitnessChecks++;
        }
        for(const x of bits(full&~S)){const P=adj[x]&S;if(pop(P)===1){if(targets.has(P))throw Error("two singleton supports");targets.add(P);swaps++;const T=(S^P)|(1<<x);if(!network.has(T))throw Error("swap not maximum");network.get(S).push(T);}}
        if(swaps>a)throw Error("too many slides");
        directed+=swaps;out.swapIncidenceChecks++;
      }
      if(directed<2*used.length)throw Error("edge incidence count");
      const visited=new Set([maxima[0]]),stack=[maxima[0]];
      while(stack.length){const S=stack.pop();for(const T of network.get(S))if(!visited.has(T)){visited.add(T);stack.push(T);}}
      if(visited.size!==maxima.length){out.disconnectedReconfigurationGraphs++;if(!out.firstDisconnected)out.firstDisconnected={n,edges:used,a,maxima,reachable:[...visited]};}
    }
  }
  return out;
}
console.log(JSON.stringify(auditCritical(),null,2));
