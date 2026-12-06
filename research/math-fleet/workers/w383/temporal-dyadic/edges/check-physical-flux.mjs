function physicalAudit() {
  const W=53562,A=71609,P=16,T=A+P, length=32*Math.ceil((2*T+7)/32), origin=T+2;
  let src=new Uint32Array(length/32),dest=new Uint32Array(length/32);
  src[origin>>>5]=1<<(origin&31);
  const words=new Uint16Array(W),first=new Uint8Array(W);
  let returned=true;
  for(let t=0;t<=T;t++){
    if(t>=A){
      for(let j=0;j<W;j++){
        const pos=origin-t+j;
        const c=(src[pos>>>5]>>>(pos&31))&1;
        if(t===A)first[j]=c;
        if(t<T)words[j]|=c<<(t%P);else if(c!==first[j])returned=false;
      }
    }
    if(t===T)break;
    // Physical bit j reads (j-1) XOR (j OR (j+1)) on the old row.
    for(let w=0;w<src.length;w++){
      const z=src[w],l=(z<<1)|((src[w-1]||0)>>>31),r=(z>>>1)|((src[w+1]||0)<<31);
      dest[w]=l^(z|r);
    }
    const tmp=src;src=dest;dest=tmp;
  }
  if(!returned)throw Error("physical prefix return");
  const degreeBits=Array.from({length:P},(_,s)=>Array.from({length:P},(_,i)=>Number((i&s)===i)));
  const toNewton=Array.from({length:P},(_,s)=>{let c=0;for(let i=0;i<P;i++)if((i&s)===s)c|=1<<i;return c;});
  const parity=w=>{w^=w>>>8;w^=w>>>4;return (0x6996>>>(w&15))&1;};
  const transform=(a,input)=>{
    let coeff=0;
    for(let t=0;t<P;t++)if(input&(1<<t))coeff^=toNewton[t];
    let mask=0;
    for(let h=0;h<P/2;h++){
      let selector=0;
      for(let i=2*h;i<P;i++){
        const top=P-1-i+2*h, lo=(i+h+1-a)&(P-1);
        if((top&lo)===lo)selector|=1<<i;
      }
      if(parity(selector&coeff))for(let t=0;t<P;t++)if(degreeBits[t][h])mask^=1<<t;
    }
    return mask;
  };
  let accumulated=0,max=0,zeros=0;const counts=new Uint32Array(256),representatives=Array(256).fill(-1);
  for(let d=0;d<W;d++){
    if(d) accumulated^=transform(d,words[d-1]&words[d]);
    const a=d+1;
    const flux=transform(a,d?words[d-1]:0)^transform(a,words[d])^transform(a+1,words[d]);
    if(flux!==accumulated||(flux&255)!==(flux>>>8))throw Error("flux "+d);
    counts[flux&255]++; if(representatives[flux&255]<0)representatives[flux&255]=d;
    if(!flux){zeros++;max=d;}
  }
  return {physical_box:length,origin,T,prefix_return:returned,zero_cuts:zeros,deepest:max,
    left_words_at_deepest:[words[max-1],words[max]],all_masks_realized:representatives.every(j=>j>=0),
    histogram:Array.from(counts),first_witness_by_8bit_mask:representatives};
}
console.log(JSON.stringify(physicalAudit(),null,2));
