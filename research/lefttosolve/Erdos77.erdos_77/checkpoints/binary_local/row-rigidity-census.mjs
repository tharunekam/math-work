function profileRigidity(maxOrder=6,constructedOrder=22) {
  function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
  const stats={graphs:0,anchor_radii:0,minority_sharp_positive:0,tight_m_ge_3:0,exhaustive_balanced_parts:0,
    constructed_multipartite:0,constructed_balanced_cuts:0,largest_constructed_order:0};
  for(let n=0;n<=maxOrder;n++){const all=(1<<n)-1;
    for(let code=0;code<2**(n*(n-1)/2);code++){stats.graphs++;const adj=Array(n).fill(0);
      for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(code>>(i*(i-1)/2+j)&1){adj[i]|=1<<j;adj[j]|=1<<i;}
      const omega=new Uint8Array(all+1),alpha=new Uint8Array(all+1);
      for(let mask=1;mask<=all;mask++){const i=31-Math.clz32(mask&-mask),rest=mask&~(1<<i);
        omega[mask]=Math.max(omega[rest],1+omega[rest&adj[i]]);
        alpha[mask]=Math.max(alpha[rest],1+alpha[rest&~adj[i]]);
      }
      const m=Math.max(omega[all],alpha[all])-1;
      for(let v=0;v<n;v++)for(let D=0;D<=Math.max(0,n-2);D++){stats.anchor_radii++;
        let R=0,B=0;
        for(let w=0;w<n;w++)if(w!==v&&pop((adj[w]^adj[v])&all&~(1<<v)&~(1<<w))<=D){
          if(adj[v]>>w&1)R|=1<<w;else B|=1<<w;
        }
        const r=pop(R),b=pop(B);
        if(r*b>D*(r+b)||Math.min(r,b)>2*D)throw Error("cross witness budget");
        if(D>0&&Math.min(r,b)===2*D)stats.minority_sharp_positive++;
        if(m>=3&&(r+b)**2+m*r*b>m*(D+1)*(r+b)+2*r*b)throw Error("mixed Turan slack");
        if(m<3||r+b!==m*(D+1))continue;
        stats.tight_m_ge_3++;
        if(r*b!==0||D>m)throw Error("purity or sharp radius");
        const S=R|B;const graph=R?adj:adj.map((row,i)=>(~row)&all&~(1<<i));
        let left=S,blocks=[];
        while(left){const w=31-Math.clz32(left&-left),P=S&~graph[w];
          if(pop(P)!==D+1||(P&left)!==P)throw Error("incorrect pure blocks");
          blocks.push(P);left^=P;
          for(let x=0;x<n;x++)if(P>>x&1)if((S&~graph[x])!==P)throw Error("not complete multipartite");
        }
        if(blocks.length!==m)throw Error("wrong part count");
        stats.exhaustive_balanced_parts++;
      }
    }
  }
  function probe(n,edge,expectedD,expectedR,expectedB){
    let r=0,b=0;
    for(let w=1;w<n;w++){let d=0;for(let x=1;x<n;x++)if(x!==w&&edge(w,x)!==edge(0,x))d++;
      if(d!==expectedD)throw Error("constructed distance: "+[n,w,d,expectedD]);
      if(edge(0,w))r++;else b++;
    }
    if(r!==expectedR||b!==expectedB)throw Error("constructed sign distribution");
    stats.largest_constructed_order=Math.max(stats.largest_constructed_order,n);
  }
  for(let m=3;m<=constructedOrder;m++)for(let D=0;D<=m;D++){
    const L=D+1,n=1+m*L;
    const edge=(i,j)=>i!==j&&(i===0||j===0||Math.floor((i-1)/L)!==Math.floor((j-1)/L));
    probe(n,edge,D,m*L,0);stats.constructed_multipartite++;
  }
  for(let D=1;D<=constructedOrder;D++){
    const side=i=>Math.floor((i-1)/(2*D)),tag=i=>Math.floor((i-1)/D)%2;
    const edge=(i,j)=> i===j?false:i===0?side(j)===0:j===0?side(i)===0:side(i)===side(j)?side(i)===0:tag(i)===tag(j);
    probe(4*D+1,edge,D,2*D,2*D);stats.constructed_balanced_cuts++;
  }
  return stats;
}
console.log(JSON.stringify(profileRigidity(),null,2));
