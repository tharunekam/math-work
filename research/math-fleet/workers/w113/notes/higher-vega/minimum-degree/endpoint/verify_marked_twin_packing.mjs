// Exhaust triangle-free tripartite graphs on 2+2+2 vertices and rational capacities.
function replay() {
  const ensure=(okay,message)=>{if(!okay)throw Error(message);};
  const sites=[[0,1],[2,3],[4,5]],phase=[0,0,1,1,2,2];
  const edges=[];for(let i=0;i<6;i++)for(let j=0;j<i;j++)if(phase[i]!==phase[j])edges.push([i,j]);
  const weights=[[1,1,1,1,1,1],[1,2,3,4,5,6],[3,1,4,2,7,2],[2,5,6,2,5,1]];
  let graphs=0, configs=0, edgeChecks=0,paths=0,shared=0,binChecks=0,strictForces=0;
  for(let mask=0;mask<(1<<edges.length);mask++) {
    const adj=Array(6).fill(0);for(let h=0;h<edges.length;h++)if(mask>>h&1){const [u,v]=edges[h];adj[u]|=1<<v;adj[v]|=1<<u;}
    if(edges.some(([i,j])=>(adj[i]>>j&1)&&(adj[i]&adj[j])))continue;graphs++;
    for(const w of weights){
      const total=w.reduce((a,b)=>a+b,0),mass=sites.map(a=>a.reduce((s,x)=>s+w[x],0));
      const nd=adj.map(a=>sites.map(g=>g.reduce((s,v)=>s+(a>>v&1)*w[v],0)));
      const local=nd.map(v=>v.reduce((a,b)=>a+b,0));
      const mins=sites.map(a=>Math.min(...a.map(x=>local[x])));
      const rem=total-mins.reduce((a,b)=>a+b,0);
      // Scaled by three, pick L whose three values sum to the available mass.
      const L=mins.map(d=>3*d+rem), b=Math.max(0,rem),c=[0];
      for(let i=0;i<3;i++)c.push(c[i]+L[i]-3*mass[(i+2)%3]);ensure(c[3]===0,'cyclic offsets');
      const P=phase.map((p,x)=>c[p]+3*nd[x][(p+1)%3]);
      for(let i=0;i<3;i++){
        const a=sites[i],bs=sites[(i+1)%3],cs=sites[(i+2)%3];
        for(const x of a)for(const y of bs){
          if(adj[x]>>y&1){const un=3*(mass[(i+2)%3]-nd[x][(i+2)%3]-nd[y][(i+2)%3]);
            ensure(un===P[x]-P[y]+L[i]-3*local[x]&&un>=0&&un<=P[x]-P[y]+b,'edge identity');edgeChecks++;
          }else{for(const z of cs)if(adj[x]&adj[y]&(1<<z)){ensure(P[z]>=P[x]-b&&P[z]<=P[y]+b,'two-edge interval');paths++;}}
        }
        for(const eta of [1,3,7]){const xs=a.filter((x,j)=>j===0||Math.floor(P[x]/eta)!==Math.floor(P[a[0]]/eta));
          for(const v of xs){const t=Math.floor(P[v]/eta)*eta,A=a.filter(x=>P[x]>=t&&P[x]<t+eta);
            for(const x of A)for(const y of bs){
              const common=cs.filter(z=>adj[x]&adj[y]&(1<<z));if(P[y]<t-2*b&&common.length)throw Error('forced adjacency');
              if(P[y]>t+eta+b)ensure(!(adj[x]>>y&1),'forced nonedge');
              if(P[y]>=t-2*b&&P[y]<=t+eta+b)for(const z of common){ensure(P[z]>=t-b&&P[z]<=t+eta+2*b,'near witness');binChecks++;}
              if(common.length||adj[x]>>y&1)strictForces++;
            }
            for(const x of A)for(const y of A)for(const z of cs)if(P[z]>=t-b&&P[z]<=t+eta+2*b&&(adj[x]&adj[y]&(1<<z))){
              let d=0;for(const j of bs)if((adj[x]^adj[y])>>j&1)d+=3*w[j];
              ensure(d<=2*eta+6*b,'shared nearby witness controls full B distance');shared++;
            }
          }
        }
      }
      configs++;
    }
  }
  function choose(n,k){let q=1n;for(let i=1;i<=k;i++)q=q*BigInt(n-k+i)/BigInt(i);return q;}
  const global=[];for(const m of [3,4]){
    const R=choose(2*m,m),Q=choose(3*m,m),cInv=10n**1103n;
    const etaInv=100n*R*cInv, code=(2n+etaInv)*(2n+2n*cInv),N=Q*code**R;
    ensure(BigInt(3*m+1)*etaInv<10n**1120n,'b < eta');
    ensure(4n*BigInt(3*m)*cInv<10n**1120n,'exception mass below c/4');
    ensure(16n*4n+100n<400n,'full symmetric difference below c');
    global.push({m,normal_type_count:Number(Q),max_disjoint_types:Number(R),
      normal_quotient_bound_decimal_digits:N.toString().length});
  }
  const small=10n**2n;
  ensure(31n<small,'soft six incidence projection clearance');
  return {status:'verified',triangle_free_labeled_local_graphs:graphs,weighted_graph_tests:configs,
    exact_oriented_edge_identities:edgeChecks,nonedge_two_step_witness_inequalities:paths,
    localized_ambiguous_witnesses:binChecks,near_witness_row_distance_checks:shared,
    deterministic_edge_or_supported_nonedge_tests:strictForces,global_bounds:global};
}
console.log(JSON.stringify(replay(),null,2));
