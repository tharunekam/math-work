/** Exact capacity upper bounds on masked contiguous blocks of width at most 20. */
export function capacities20(){
  const table=new Uint8Array(1<<20);
  for(let w=1;w<table.length;w++){
    let d=1,hits=0;
    for(;3*d<20;d++){hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(hits)break;}
    if(!hits){table[w]=table[w&(w-1)]+1;continue;}
    const bit=hits&-hits;
    table[w]=Math.max(table[w^bit],table[w^(bit<<d)],table[w^(bit<<(2*d))],table[w^(bit<<(3*d))]);
  }
  return table;
}
export function buildTerminalForest(rows){
  const cap=capacities20(), full=2**23-1, cache=new Map();
  function partition(mask){
    if(cache.has(mask))return cache.get(mask);
    const score=new Uint8Array(24),choice=new Uint8Array(24);
    for(let pos=22;pos>=0;pos--){
      score[pos]=24;
      for(let len=1;len<=Math.min(20,23-pos);len++){
        const total=cap[(mask>>>pos)&(2**len-1)]+score[pos+len];
        if(total<score[pos]){score[pos]=total;choice[pos]=len;}
      }
    }
    const parts=[];for(let p=0;p<23;p+=choice[p])parts.push(choice[p]);
    const result={cap:score[0],parts};cache.set(mask,result);return result;
  }
  const lines=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
    let before=0n,far=0;
    for(let j=0;j<4;j++){const v=a+j*d;if(v<67)before|=1n<<BigInt(v);else far|=2**(v-67);}
    if(far)lines.push([before,far]);
  }
  const pop=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
  let nodes=0,leaves=0,worst=0,initial=0;
  const roots=rows.map(([left,near,expected,need])=>{
    const held=BigInt(left)|(BigInt(near)<<45n),active=lines.filter(([b])=>(b&held)===b).map(e=>e[1]);
    let never=0;for(const e of active)if(!(e&(e-1)))never|=e;
    let avail=full^never;if(avail!==expected)throw Error('physical availability');
    const before=nodes;
    function visit(live,on,edges){
      nodes++;
      const bound=partition(live);
      if(bound.cap<need){leaves++;return {parts:bound.parts};}
      const extra=Array(23).fill(0);
      for(const e of edges){const rest=e&~on;if(pop(rest)!==2)continue;
        const a=rest&-rest,b=rest^a;
        extra[31-Math.clz32(a)]|=b;extra[31-Math.clz32(b)]|=a;
      }
      let best=-1,smallest=25,most=-1;
      for(let r=live&~on;r;r&=r-1){
        const bit=r&-r,i=31-Math.clz32(bit),score=partition(live&~extra[i]).cap;
        const n=pop(extra[i]);
        if(score<smallest||(score===smallest&&n>most)){best=i;smallest=score;most=n;}
      }
      if(best<0)throw Error('physical counterexample');
      const bit=2**best,next=live&~extra[best];
      const no=visit(live^bit,on,edges.filter(e=>!(e&bit)));
      const yes=visit(next,on|bit,edges.filter(e=>!(e&~next)));
      return {split:67+best,no,yes};
    }
    const tree=visit(avail,0,[...new Set(active.filter(e=>!(e&never)))]);
    const used=nodes-before;worst=Math.max(worst,used);if(used===1)initial++;
    return {left,near,far:expected,need,nodes:used,tree};
  });
  return {stats:{roots:roots.length,nodes,leaves,worst,initial,distinctPartitionMasks:cache.size},roots};
}