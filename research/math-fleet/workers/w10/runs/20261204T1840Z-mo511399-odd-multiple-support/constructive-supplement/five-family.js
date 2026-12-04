function squareRoot(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);while(true){let y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y;}}
function scan(tmax,xmax){
  const mod=64*9*5*7*11,ok=new Uint8Array(mod);
  for(let i=0;i<mod;i++)ok[i*i%mod]=1;
  let curves=0,prefilter=0;const histogram={},rows=[];
  for(let t=3;t<=tmax;t++){
    const N=t*t*t+t;if((N-2)%4!==0)continue;
    const b=(N-2)/4,c=b+1, xs=new Set([String(4*N)]);
    if(squareRoot((1n+BigInt(t)*BigInt(4*N))*(1n+BigInt(b)*BigInt(4*N))*(1n+BigInt(c)*BigInt(4*N)))===null)throw Error('anchor');
    let v0=1,v1=1,v2=1;curves++;
    for(let x=1;x<=xmax;x++){
      v0=(v0+t)%mod;v1=(v1+b)%mod;v2=(v2+c)%mod;
      if(!ok[(v0*v1%mod)*v2%mod])continue;prefilter++;
      const X=BigInt(x);const w=(1n+BigInt(t)*X)*(1n+BigInt(b)*X)*(1n+BigInt(c)*X);
      if(squareRoot(w)!==null)xs.add(String(x));
    }
    const n=xs.size;histogram[n]=(histogram[n]||0)+1;
    if(n>=2)rows.push({t,b,c,inputs:[...xs]});
  }
  return{tmax,xmax,curves,prefilter,histogram,rows};
}
console.log(JSON.stringify(scan(1023,8192)));
