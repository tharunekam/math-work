function checkDirectedCores() {
  function insist(claim) { if (!claim) throw Error("core spectrum invariant failed"); }
  function pop(mask) { let count=0; while(mask){mask&=mask-1;count++;} return count; }
  const bySize=[];
  for(let n=0;n<=4;n++){
    const full=(1<<n)-1,masks=1<<(n*n);
    const result={vertices:n,relations:masks,threshold_cases:0,stable_candidates_checked:0,rank_class_checks:0,nonempty_stable_cores:0,max_first_fixed_stage:0};
    for(let relation=0;relation<masks;relation++){
      const nbr=Array.from({length:n},(_,v)=>(relation>>(n*v))&full);
      for(let k=0;k<=n+1;k++){
        function step(mask){let keep=0;for(let v=0;v<n;v++)if((mask&(1<<v))&&pop(nbr[v]&mask)>=k)keep|=1<<v;return keep;}
        const levels=[full],rank=Array(n).fill(-1);
        for(;;){const prev=levels.at(-1),next=step(prev);if(next===prev)break;for(let v=0;v<n;v++)if((prev^next)&(1<<v))rank[v]=levels.length-1;levels.push(next);}
        const delta=levels.length-1,core=levels.at(-1);result.threshold_cases++;result.max_first_fixed_stage=Math.max(result.max_first_fixed_stage,delta);
        if(core)result.nonempty_stable_cores++;
        insist(delta<=pop(full^core)&&delta<n+1);
        for(let s=0;s<=full;s++){result.stable_candidates_checked++;if(step(s)===s)insist((s&core)===s);}
        const impressed=new Set(rank.filter(r=>r>=0));insist(impressed.size===delta);
        for(let a=0;a<delta;a++){result.rank_class_checks++;insist(impressed.has(a));}
        for(let v=0;v<n;v++){
          for(let a=0;a<=delta+1;a++)insist(Boolean((levels[Math.min(a,delta)]>>v)&1)===Boolean((core&(1<<v))||a<=rank[v]));
          if(rank[v]>=0){let high=core;for(let w=0;w<n;w++)if(rank[w]>=rank[v])high|=1<<w;insist(pop(nbr[v]&high)<k);}
        }
      }
    }bySize.push(result);
  }return bySize;
}

console.log(JSON.stringify(checkDirectedCores(), null, 2));
