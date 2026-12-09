function packedCoverScan(kernels,parity,T=144){
  const fib=[0n,1n];for(let t=2;t<=2*T;t++)fib.push(fib[t-1]+fib[t-2]);
  const offsets=[];
  for(let t=6;t<=T;t++){
    const a=fib[2*t-1]+fib[t]**2n,b=fib[2*t-3]+fib[t]**2n;
    if(Number(a%2n)!==parity)offsets.push(a);
    if(t%3===1&&Number(b%2n)!==parity)offsets.push(b);
  }
  for(const w of [9,14,17,22,30,59])if(w%2!==parity)offsets.push(BigInt(w));
  const N=offsets.length;
  if(N<65||N>96)throw Error("three unsigned 32-bit words required");
  const fullTail=N===96?-1:(2**(N-64)-1)|0;
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
  const tables=new Map();
  for(const {ps} of kernels)for(const p of ps)if(!tables.has(p)){
    const groups=new Map(),lookup=[];
    for(let i=0;i<N;i++){
      const v=Number(offsets[i]%BigInt(p));
      if(!groups.has(v))groups.set(v,{v,x:0,y:0,z:0,size:0});
      const g=groups.get(v);g.size++;
      if(i<32)g.x|=1<<i;else if(i<64)g.y|=1<<(i-32);else g.z|=1<<(i-64);
      lookup.push(g);
    }
    tables.set(p,{p,lookup,groups:[...groups.values()].sort((a,b)=>b.size-a.size)});
  }
  let nodes=0;
  const found=[];
  for(const {m,ps} of kernels){
    const bases=ps.map(p=>tables.get(p)).sort((a,b)=>b.groups[0].size-a.groups[0].size);
    const k=bases.length,chosen=new Int16Array(k).fill(-1),results=new Set(),costs=new Uint8Array(k*(k+1));
    function go(x,y,z,n,avail,depth){
      nodes++;
      if(!n){
        const coords=[];for(let j=0;j<k;j++)if(chosen[j]>=0)coords.push([bases[j].p,chosen[j]]);
        coords.sort((a,b)=>a[0]-b[0]);results.add(JSON.stringify(coords));return;
      }
      if(!avail)return;
      const start=depth*k;let upper=0;
      for(let bits=avail;bits;bits&=bits-1){
        const j=31-Math.clz32(bits&-bits),gs=bases[j].groups;
        let top=0;
        for(let i=0;i<gs.length;i++){
          const g=gs[i];if(g.size<=top)break;
          const amt=pop(x&g.x)+pop(y&g.y)+pop(z&g.z);if(amt>top)top=amt;
        }
        costs[start+j]=top;upper+=top;
      }
      if(upper<n)return;
      const slack=upper-n;
      let best=0,anchor=-1,rating=1e9,seen=0;
      select:for(let w=0;w<3;w++){
        for(let word=w===0?x:w===1?y:z;word;word&=word-1){
          const idx=32*w+31-Math.clz32(word&-word);
          let choices=0,score=0;
          for(let bits=avail;bits;bits&=bits-1){
            const bit=bits&-bits,j=31-Math.clz32(bit),g=bases[j].lookup[idx],need=costs[start+j]-slack;
            if(g.size<need)continue;
            const hit=pop(x&g.x)+pop(y&g.y)+pop(z&g.z);
            if(hit>=need){choices|=bit;score+=1000+hit}
          }
          if(!choices)return;
          if(score<rating){rating=score;best=choices;anchor=idx}
          if((choices&(choices-1))===0||++seen>=8)break select;
        }
      }
      for(let bits=best;bits;bits&=bits-1){
        const bit=bits&-bits,j=31-Math.clz32(bit),g=bases[j].lookup[anchor];
        const hit=pop(x&g.x)+pop(y&g.y)+pop(z&g.z);
        chosen[j]=g.v;
        go(x&~g.x,y&~g.y,z&~g.z,n-hit,avail^bit,depth+1);
        chosen[j]=-1;
      }
    }
    go(-1,-1,fullTail,N,(1<<k)-1,0);
    if(results.size)found.push({m,solutions:[...results].map(JSON.parse)});
  }
  return {parity,T,sample:N,kernels:kernels.length,nodes,found};
}

module.exports = { packedCoverScan };
