export function zeroPeriodCensus(p,seed,limit) {
  const tick=(n,b)=>(n>>1n)^(n|((n<<1n)+BigInt(b)));
  const bit=(z,t)=>Number((z>>BigInt(t%p))&1n);
  const hist=new Map(); let nodes=0,leaves=0,unresolved=0,record=-1,word=null,excluded=0;
  function add(t,z,count) {
    hist.set(t,(hist.get(t)||0)+count);
    if(t>record){record=t;word=z.toString(16);}
  }
  function visit(t,z,n,b) {
    nodes++;
    if(t===p-1) {
      if(z===0n){excluded++;return;}
      leaves++;
      for(let j=t;j<limit;j++) {
        const v=bit(z,j);
        if(v===1&&Number(n&1n)===bit(z,j+1)){add(j,z,1);return;}
        n=tick(n,v);
      }
      unresolved++;return;
    }
    const next=tick(n,b);
    for(let d=0;d<=1;d++) {
      const code=z+(BigInt(d)<<BigInt(t+1));
      if(b===1&&Number(n&1n)===d)add(t,code,2**(p-t-2));
      else visit(t+1,code,next,d);
    }
  }
  visit(0,0n,BigInt(seed),0);visit(0,1n,BigInt(seed),1);
  const accounted=[...hist.values()].reduce((a,b)=>a+b,0)+unresolved;
  if(excluded!==1||accounted!==2**p-1)throw Error("incomplete word partition");
  return {seed,p,limit,word_count:accounted,prefix_nodes:nodes,complete_words:leaves,latest_hit:record,first_record_hex:word,unresolved,hist:Object.fromEntries([...hist].sort((a,b)=>a[0]-b[0]))};
}
