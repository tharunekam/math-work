function anchoredPrefix(n,p,q,ar,anchor,seed,stopFirst) {
  const cap=k=>Math.floor(p*k**3/q),max=cap(n),words=Math.ceil((3*max+1)/32)+2;
  if(!Number.isInteger(n)||n<3||n>16||p<1||q<1||ar<3||ar>n||anchor<ar-1||anchor>cap(ar)||max>3000||seed.length+1>=ar)throw Error('unsupported anchor or prefix');
  const row=new Int32Array(n),sel=new Int32Array(n);
  const ps=Array.from({length:n+1},()=>new Int32Array(n*(n+1)/2));
  const ts=Array.from({length:n+1},()=>new Uint32Array(words));
  const blocked=Array.from({length:n+1},()=>new Uint32Array(Math.ceil((max+1)/32)+2));
  const by=new Float64Array(n+1);let solutions=0,first=null;
  row[ar-1]=sel[1]=anchor;
  for(let i=0;i<=3;i++){const s=i*anchor;ts[2][s>>>5]|=1<<(s&31);if(i<3)ps[2][i]=s;}
  function dfs(k) {
    by[k]++;
    if(k===n){solutions++;if(!first)first=Array.from(row);return stopFirst;}
    const rank=k<ar?k:k+1;
    let lo=row[rank-2]+1,hi=cap(rank);
    if(rank<ar)hi=Math.min(hi,anchor-(ar-rank));
    if(rank-2<seed.length){lo=Math.max(lo,seed[rank-2]);hi=Math.min(hi,seed[rank-2]);}
    if(lo>hi)return false;
    const firstW=lo>>>5,lastW=hi>>>5,t=ts[k],pairs=ps[k],b=blocked[k];
    b.fill(0,firstW,lastW+1);
    const top=3*Math.max(anchor,row[rank-2]),count=k*(k+1)/2;
    for(let j=0;j<count;j++){
      const v=pairs[j],shift=v&31,off=v>>>5,stop=Math.min(lastW,(top-v)>>>5);
      if(shift){for(let w=firstW;w<=stop;w++)b[w]|=(t[w+off]>>>shift)|(t[w+off+1]<<(32-shift));}
      else{for(let w=firstW;w<=stop;w++)b[w]|=t[w+off];}
    }
    for(let w=firstW;w<=lastW;w++){
      let avail=(~b[w])>>>0;
      if(w===firstW)avail=(avail&(-1<<(lo&31)))>>>0;
      if(w===lastW&&(hi&31)!==31)avail=(avail&((1<<((hi&31)+1))-1))>>>0;
      while(avail){
        const x=32*w+31-Math.clz32(avail&-avail);avail=(avail&(avail-1))>>>0;
        let s=3*x;if((t[s>>>5]>>>(s&31))&1)continue;
        let okay=true;for(let j=0;j<k;j++){s=2*x+sel[j];if((t[s>>>5]>>>(s&31))&1){okay=false;break;}}
        if(!okay)continue;
        const nt=ts[k+1],np=ps[k+1];nt.set(t);np.set(pairs.subarray(0,count));
        for(let j=0;j<count;j++){s=x+pairs[j];nt[s>>>5]|=1<<(s&31);}
        for(let j=0;j<k;j++){s=2*x+sel[j];nt[s>>>5]|=1<<(s&31);np[count+j]=x+sel[j];}
        s=3*x;nt[s>>>5]|=1<<(s&31);np[count+k]=2*x;
        row[rank-1]=sel[k]=x;
        if(dfs(k+1))return true;
      }
    }
    return false;
  }
  dfs(2);return {n,p,q,anchor_rank:ar,anchor,seed,stop_first:stopFirst,by_depth:Array.from(by),nodes:by.reduce((a,b)=>a+b,0),solutions,first};
}

if (typeof require !== "undefined" && require.main === module) {
  const [n,p,q,ar,a,stop,...seed]=process.argv.slice(2).map(Number);
  process.stdout.write(JSON.stringify(anchoredPrefix(n,p,q,ar,a,seed,!!stop))+"\n");
}
