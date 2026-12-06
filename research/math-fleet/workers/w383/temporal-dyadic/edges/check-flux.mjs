function verify() {
  const summary=[];
  for(const side of ["left","right"]) {
    for(let width=1;width<=32;width++){
      const n=width+2, keep=(1n<<BigInt(n))-1n, xs=[], seen=new Map();
      let x=1n;
      while(!seen.has(x)&&xs.length<65536){
        seen.set(x,xs.length); xs.push(x);
        x=(side==="left"?((x<<2n)^((x<<1n)|x)):(x^((x<<1n)|(x<<2n))))&keep;
      }
      if(!seen.has(x))continue;
      const start=seen.get(x), rho=xs.length-start;
      if(rho>128)continue;
      const mod=i=>(i%rho+rho)%rho;
      const word=i=>Array.from({length:rho},(_,t)=>i<0?0:Number((xs[start+mod(t-start)]>>BigInt(i))&1n));
      const kernel=[1n], top=(1n<<BigInt(rho))-1n;
      const rotate=v=>((v<<1n)&top)|(v>>BigInt(rho-1));
      for(let u=1;u<rho;u++){const v=kernel[u-1],w=rotate(v);kernel.push(v^w^rotate(w));}
      const mask=(a,b)=>Array.from({length:rho},(_,t)=>{
        let v=0;
        for(let u=0;u<rho;u++)v^=b[mod(t+u)]*Number((kernel[rho-1-u]>>BigInt(mod(t-a)))&1n);
        return v;
      });
      const sum=Array(rho).fill(0);
      for(let j=0;j<width;j++){
        const l=word(j),r=word(j+1),v=mask(j+(side==="left"?1:2),l.map((b,i)=>b&r[i]));
        for(let i=0;i<rho;i++)sum[i]^=v[i];
      }
      const a=width+(side==="left"?1:2), ix=width-(side==="left"?1:0);
      const v=mask(a,word(ix)),w=mask(a,word(ix+1)),z=mask(a+1,word(ix+1));
      const flux=v.map((b,i)=>b^w[i]^z[i]);
      if(sum.some((b,i)=>b!==flux[i]))throw Error("boundary at "+side+width);
      if(rho>=2&&sum.some((b,i)=>b!==sum[(i+rho/2)%rho]))throw Error("period");
      summary.push({side,width,settled:start,period:rho,phase_checks:rho,mask_ones:sum.reduce((a,b)=>a+b,0)});
    }
  }
  return summary;
}
console.log(JSON.stringify(verify(),null,2));
