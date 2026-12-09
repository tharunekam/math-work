function independentRadicalDecision(kernels,parity,limit=169){
  const f=[0n,1n];for(let i=2;i<=2*limit;i++)f.push(f[i-1]+f[i-2]);
  const ds=[];
  for(const x of [9,14,17,22,30,59])if(x%2!==parity)ds.push(BigInt(x));
  for(let t=6;t<=limit;t++){
    const a=f[t]**2n+f[2*t-1],b=f[t]**2n+f[2*t-3];
    if(Number(a%2n)!==parity)ds.push(a);
    if(t%3===1&&Number(b%2n)!==parity)ds.push(b);
  }
  const N=ds.length;if(N<=96||N>128)throw Error("four words required");
  const tail=N===128?-1:(2**(N-96)-1)|0;
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
  const table=new Map();
  for(const k of kernels)for(const p of k.ps)if(!table.has(p)){
    const residues=new Map();
    ds.forEach((d,i)=>{const r=Number(d%BigInt(p));let g=residues.get(r);if(!g){g={r,a:0,b:0,c:0,d:0,size:0};residues.set(r,g)}g[["a","b","c","d"][i>>>5]]|=1<<(i&31);g.size++});
    table.set(p,[...residues.values()].sort((a,b)=>b.size-a.size));
  }
  let nodes=0;
  const possible=[];
  for(const k of kernels){
    const groups=k.ps.map(p=>table.get(p)),count=groups.length,capacities=new Uint8Array(count*(count+1));
    function hit(a,b,c,d,g){return pop(a&g.a)+pop(b&g.b)+pop(c&g.c)+pop(d&g.d)}
    function solve(a,b,c,d,n,remaining,depth){
      nodes++;if(!n)return true;if(!remaining)return false;
      const offset=depth*count;let upper=0;
      for(let bits=remaining;bits;bits&=bits-1){
        const j=31-Math.clz32(bits&-bits),opts=groups[j];let best=0;
        for(const g of opts){if(g.size<=best)break;const v=hit(a,b,c,d,g);if(v>best)best=v}
        upper+=best;capacities[offset+j]=best;
      }
      if(upper<n)return false;
      let select=-1,branching=Infinity;
      for(let bits=remaining;bits;bits&=bits-1){
        const j=31-Math.clz32(bits&-bits),need=n-upper+capacities[offset+j];
        if(!capacities[offset+j])continue;
        let allowed=0;
        for(const g of groups[j]){
          if(g.size<Math.max(need,1))break;
          if(hit(a,b,c,d,g)>=Math.max(need,1)&&++allowed>=branching)break;
        }
        if(!allowed)return false;
        if(allowed<branching){branching=allowed;select=j;if(allowed===1)break}
      }
      if(select<0)return false;
      const need=Math.max(1,n-upper+capacities[offset+select]),rest=remaining^(1<<select);
      for(const g of groups[select]){
        if(g.size<need)break;
        const h=hit(a,b,c,d,g);
        if(h>=need && solve(a&~g.a,b&~g.b,c&~g.c,d&~g.d,n-h,rest,depth+1))return true;
      }
      return false;
    }
    if(solve(-1,-1,-1,tail,N,(1<<count)-1,0))possible.push(k.m);
  }
  return {parity,limit,sample:N,radicals:kernels.length,nodes,possible};
}

module.exports = { independentRadicalDecision };
