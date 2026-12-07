
function independentRegularNine(ordinary,rows) {
  function pop(m){let n=0;for(;m;m&=m-1)n++;return n;}
  const degree=Array.from({length:8},(_,i)=>ordinary.filter(t=>t&(1<<i)).length);
  const stats={incoming:0,degreeCompatible:0,k4Free:0};
  for(let incoming=0;incoming<256;incoming++){
    stats.incoming++;const forced=Array(8).fill(0);
    for(let i=0;i<8;i++)if(incoming&(1<<i))for(let bits=rows[i];bits;bits&=bits-1){
      const j=31-Math.clz32(bits&-bits);forced[i]++;forced[j]++;
    }
    let out=0,positive=-1,invalid=false;
    for(let i=0;i<8;i++){
      const required=degree[i]-8-forced[i];
      if(required<0){invalid=true;break;}
      if(required){
        out|=1<<i;
        if(positive<0)positive=required;
        else if(required!==positive){invalid=true;break;}
      }
    }
    if(invalid||(out&incoming))continue;
    const choices=[];
    if(out){if(pop(out)-1===positive)choices.push(out);}
    else{
      choices.push(0);
      for(let b=255^incoming;b;b&=b-1)choices.push(b&-b);
    }
    for(const outgoing of choices){
      stats.degreeCompatible++;
      const newRows=rows.map((r,i)=>r|((incoming&(1<<i))?256:0)).concat([outgoing]),edges=new Set();
      for(let m=0;m<512;m++)if(pop(m)===3){
        let isFork=false;for(let b=m;b;b&=b-1){const bit=b&-b,i=31-Math.clz32(bit),other=m^bit;if((newRows[i]&other)===other)isFork=true;}
        if(!isFork)edges.add(m);
      }
      if(edges.size!==45)throw Error("regular child edge count");
      for(let i=0;i<9;i++){let d=0;for(const m of edges)if(m&(1<<i))d++;if(d!==15)throw Error("regular child degree");}
      let bad=false;
      for(let m=0;m<512;m++)if(pop(m)===4){
        let count=0;for(let b=m;b;b&=b-1)if(edges.has(m^(b&-b)))count++;
        if(count===4){bad=true;break;}
      }
      if(!bad)stats.k4Free++;
    }
  }
  return stats;
}

module.exports={independentRegularNine};
