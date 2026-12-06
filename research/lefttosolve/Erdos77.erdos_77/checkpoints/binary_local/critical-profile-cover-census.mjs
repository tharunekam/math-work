function criticalCoverCensus(maxSmall=6,randomSamples=2000) {
  let seed=0x77a51b93;
  function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
  const out={small_graphs:0,large_graphs:0,large_graph_samples:randomSamples,seed_hex:'77a51b93',one_color_covered:0,
    two_color_covered_m_ge_3:0,nontrivial_global_tests:0,marked_inequality_tests:0,greedy_tight:0,
    proper_colorings_constructed:0,nontrivial_largest_order:0,global_tight:0};
  function check(adj,small){
    const n=adj.length,all=(1<<n)-1;
    // Exact maximum clique and independent set for the full graph and each neighborhood.
    const memo=new Map(),memoB=new Map();
    function clique(mask,flip){if(!mask)return 0;const map=flip?memoB:memo;if(map.has(mask))return map.get(mask);
      const p=mask&-mask,x=31-Math.clz32(p),rest=mask^p;
      const a=Math.max(clique(rest,flip),1+clique(rest&(flip?~adj[x]:adj[x]),flip));map.set(mask,a);return a;
    }
    const m=Math.max(clique(all,false),clique(all,true))-1;
    if(m<=0)return;
    function witness(mask,size,flip){if(!size)return 0;if(!mask)throw Error('missing clique');
      const p=mask&-mask,x=31-Math.clz32(p),rest=mask^p,h=rest&(flip?~adj[x]:adj[x]);
      return clique(h,flip)>=size-1?p|witness(h,size-1,flip):witness(rest,size,flip);
    }
    for(let v=0;v<n;v++){
      const av=all^(1<<v),nb=av&~adj[v],nr=av&adj[v];
      const redCover=clique(nr,false)>=m,blueCover=clique(nb,true)>=m;
      const P=redCover?witness(nr,m,false):0,Q=blueCover?witness(nb,m,true):0;
      const dist=Array.from({length:n},(_,x)=>pop((adj[v]^adj[x])&av&~(1<<x)));
      for(let D=1;D<=Math.max(1,n-2);D++){
        let R=0,B=0;for(let x=0;x<n;x++)if(x!==v&&dist[x]<=D){if(adj[v]>>x&1)R|=1<<x;else B|=1<<x;}
        function side(C,W,flip){const t=pop(C);
          let E=0;for(let i=0;i<n;i++)if(C>>i&1){const row=flip?all&~adj[i]&~(1<<i):adj[i];if(!(row&W))E|=1<<i;}
          const color=Array(n).fill(-1);for(let i=0;i<n;i++)if(E>>i&1)color[i]=0;
          for(let i=0;i<n;i++)if((C&~E)>>i&1){const forbid=new Set();for(let j=0;j<n;j++)if(color[j]>=0&&(flip?!!(adj[i]>>j&1):!(adj[i]>>j&1)))forbid.add(color[j]);
            let c=0;while(forbid.has(c))c++;if(c>=D)throw Error('greedy palette exhausted');color[i]=c;}
          for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(color[i]>=0&&color[i]===color[j]&&(flip?!!(adj[i]>>j&1):!(adj[i]>>j&1)))throw Error('invalid complement coloring');
          if(t*t>m*(D*t+pop(E))||t>m*D)throw Error('covered color bound');
          if(t===m*D)out.greedy_tight++;
          out.proper_colorings_constructed++;out.one_color_covered++;out.marked_inequality_tests++;
        }
        if(blueCover)side(R,Q,false);if(redCover)side(B,P,true);
        if(redCover&&blueCover&&m>=3){out.two_color_covered_m_ge_3++;
          if(pop(R|B)>m*D+1)throw Error('both-color bound');
          if(m*D+1<n-1){out.nontrivial_global_tests++;out.nontrivial_largest_order=Math.max(out.nontrivial_largest_order,n);}
          if(pop(R|B)===m*D+1)out.global_tight++;
        }
      }
    }
  }
  for(let n=0;n<=maxSmall;n++)for(let code=0;code<2**(n*(n-1)/2);code++){const a=Array(n).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(code>>(i*(i-1)/2+j)&1){a[i]|=1<<j;a[j]|=1<<i;}
    check(a,true);out.small_graphs++;}
  for(let z=0;z<randomSamples;z++){const n=10+rnd()%9,a=Array(n).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(rnd()>>>31){a[i]|=1<<j;a[j]|=1<<i;}
    check(a,false);out.large_graphs++;
  }
  return out;
}
console.log(JSON.stringify(criticalCoverCensus(),null,2));
