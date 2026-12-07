/** Intersect compatibility bitsets over the complete catalogue of the opposite parity. */
export function indexedParityCensus(profiles) {
  const all=[],stats=[];
  const spread=(w,p)=>{let out=0;for(let i=0;i<23;i++)if(w&(1<<i))out+=2**(2*i+p);return out;};
  for(const [p,k] of [[0,12],[0,13],[0,14],[1,12],[1,13]]){
    const n=23-p,m=22+p,outer=profiles[n][k],moving=profiles[m][23-k];
    const width=Math.ceil(moving.length/32),pairs=[];
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)pairs.push({i,j,conditions:[]});
    const cross=[];
    for(let a=0;a<45;a++)for(let d=1;a+3*d<45;d+=2){
      const sites=[a,a+d,a+2*d,a+3*d],fixed=sites.filter(z=>z%2===p).map(z=>z>>1),
        other=sites.filter(z=>z%2!==p).map(z=>z>>1),cond=(1<<fixed[0])|(1<<fixed[1]);
      const pair=pairs.find(t=>t.i===other[0]&&t.j===other[1]);
      if(!pair.conditions.includes(cond))pair.conditions.push(cond);
      cross.push([a,d,cond,pair.i,pair.j]);
    }
    const entries=pairs.filter(row=>row.conditions.length);
    for(const row of entries){
      const bits=new Uint32Array(width),mask=(1<<row.i)|(1<<row.j);
      let size=0;
      for(let i=0;i<moving.length;i++)if((moving[i]&mask)===mask){bits[i>>>5]|=1<<(i%32);size++;}
      row.bits=bits;row.size=size;
    }
    entries.sort((a,b)=>b.size-a.size||a.i-b.i||a.j-b.j);
    let tests=0,activePairs=0,accepted=0,nonempty=0,nonzeroBlocks=0;
    const last=moving.length%32===0?0xffffffff:2**(moving.length%32)-1;
    for(const u of outer){
      const edges=entries.filter(e=>e.conditions.some(c=>(u&c)===c));
      activePairs+=edges.length;
      const fixedWord=spread(u,p);let hits=0;
      for(let block=0;block<width;block++){
        let alive=block===width-1?last:-1;
        for(const e of edges){tests++;alive &= ~e.bits[block];if(!alive)break;}
        if(alive)nonzeroBlocks++;
        for(let b=alive;b;b&=b-1){
          const index=32*block+31-Math.clz32(b&-b);
          all.push(fixedWord+spread(moving[index],1-p));hits++;accepted++;
        }
      }
      if(hits)nonempty++;
    }
    stats.push({fixed_parity:p,fixed_size:k,moving_size:23-k,fixed_masks:outer.length,moving_masks:moving.length,
      candidate_pairs:outer.length*moving.length,odd_step_progressions:cross.length,pair_columns:entries.length,
      active_pair_instances:activePairs,uint32_intersections:tests,nonempty_blocks:nonzeroBlocks,nonempty_fixed:nonempty,accepted});
  }
  all.sort((a,b)=>a-b);return {all,stats};
}
