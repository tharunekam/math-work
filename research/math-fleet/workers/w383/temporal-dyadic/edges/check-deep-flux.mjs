function census(width, first, rho) {
  const widthMask=(1n<<BigInt(width))-1n;
  let row=1n, initial, actual;
  const phased=Array(rho);
  for(let t=0;t<=first+rho;t++){
    if(t===first) initial=row;
    if(t>=first&&t<first+rho) phased[t%rho]=row.toString(16);
    if(t===first+rho){actual=row;break;}
    row=((row<<2n)^((row<<1n)|row))&widthMask;
  }
  if(actual!==initial)throw Error("the requested physical prefix has not returned");
  const at=(t,j)=>j<0?0:((parseInt(phased[t][phased[t].length-1-(j>>2)]||"0",16)>>(j&3))&1);
  const top=(1<<rho)-1,rotate=v=>((v<<1)&top)|(v>>>(rho-1)),g=[1];
  for(let i=1;i<rho;i++){let z=g[i-1],w=rotate(z);g.push(z^w^rotate(w));}
  const mod=v=>(v%rho+rho)%rho;
  const elementary=Array.from({length:rho},(_,a)=>Array.from({length:rho},(_,s)=>{
    let word=0;
    for(let t=0;t<rho;t++) word|=((g[rho-1-mod(s-t)]>>>mod(t-a))&1)<<t;
    return word;
  }));
  const mask=(a,w)=>{let result=0;for(let s=0;s<rho;s++)if(w&(1<<s))result^=elementary[mod(a)][s];return result;};
  let prev=0, running=0, highest=0, proof, audit=0;
  const histogram=new Map(), zeros=[];
  for(let j=0;j<width;j++){
    let curr=0;for(let t=0;t<rho;t++)curr|=at(t,j)<<t;
    if(j)running^=mask(j,prev&curr);
    const flux=mask(j+1,prev)^mask(j+1,curr)^mask(j+2,curr);
    if(flux!==running)throw Error("telescope at "+j);
    if((flux&255)!==((flux>>>8)&255))throw Error("half-period");
    histogram.set(flux,(histogram.get(flux)||0)+1);
    if(!flux){zeros.push(j);highest=j;proof={left0:prev,left1:curr,phase:j%rho};}
    prev=curr;audit++;
  }
  return {width,first,rho,finite_return:first+rho,checked_cuts:audit,distinct_masks:histogram.size,
    zero_cut_count:zeros.length,deepest_zero_cut:highest,deepest_zero_cell_traces:proof,
    last_zeros:zeros.slice(-12),mask_histogram:Array.from(histogram).sort((a,b)=>a[0]-b[0])};
}
console.log(JSON.stringify(census(53562,71609,16),null,2));
