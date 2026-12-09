function screenedComplementary(high, fromMask=0, afterMask=65536, exact=false, probe=null, lowerHigh=0n) {
  const U=BigInt(high), B=U*(U+1n), loValue=BigInt(lowerHigh), lowProduct=loValue*(loValue+1n), primeSeed=[];
  if(loValue<0n||loValue>U)throw Error('bad interval');
  for(let n=2;n<200;n++){if(primeSeed.every(p=>p*p>n||n%p!==0))primeSeed.push(n);}
  const starts=[],fp=primeSeed.slice(0,16),tail=primeSeed.slice(16),headProducts=[1n];
  for(const p of tail)headProducts.push(headProducts.at(-1)*BigInt(p));
  let min23=B+1n,min24=B+1n;
  for(let s=1;s<65536;s+=2){
    if((s&4095)===4095)continue;
    let a=1n,cs=0;for(let i=0;i<16;i++)if(s&(1<<i)){a*=BigInt(fp[i]);cs++;}
    if(cs>13)continue;
    const k=24-cs,low=a*headProducts[k],short=a*headProducts[k-1];
    if(short<min23)min23=short;if(low<min24)min24=low;
    if(low<=B&&s>=fromMask&&s<afterMask)starts.push([s,k,a]);
  }
  const primeCap=Number(B/min23), maxMultiple=Number(B/min24);
  if(primeCap>1000000||!Number.isSafeInteger(maxMultiple))throw Error("range");
  const sieve=new Uint8Array(primeCap+1),ps=[];
  for(let p=2;p<=primeCap;p++){if(sieve[p])continue;ps.push(p);if(p*p<=primeCap)for(let j=p*p;j<=primeCap;j+=p)sieve[j]=1;}
  const bs=ps.map(BigInt),mins=ps.map((_,i)=>{let u=[1n];for(let k=1;k<=24&&i+k<=bs.length;k++)u.push(u[k-1]*bs[i+k-1]);return u;});
  let dcount=0,qcount=0,roots=0,maximumQ=0;const hits=[];
  const mods=[157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251];
  const groups=[];
  for(let j=0;j<mods.length;j+=6){
    const m=mods.slice(j,j+6).reduce((a,p)=>a*p,1);
    if(!Number.isSafeInteger(m))throw Error("inexact modulus");
    groups.push(BigInt(m));
  }
  const wc=(ps.length+31)>>>5;
  const screens=mods.map(p=>{
    const squares=new Uint8Array(p),masks=new Uint32Array(p*wc);
    for(let x=0;x<p;x++)squares[x*x%p]=1;
    for(let a=0;a<p;a++)for(let j=0;j<ps.length;j++){
      if(squares[(4*a*ps[j]+1)%p])masks[a*wc+(j>>>5)]|=1<<(j&31);
    }
    return masks;
  });
  const residues=new Uint32Array(mods.length), offsets=new Uint32Array(mods.length);
  function upper(x,lo){let hi=ps.length;while(lo<hi){const m=(lo+hi)>>>1;if(ps[m]<=x)lo=m+1;else hi=m;}return lo;}
  function sqrt(x){let v=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const y=(v+x/v)>>1n;if(y>=v)return v;v=y;}}
  function go(i,k,cap,a){
    if(k===1){
      const n=Number(cap);if(!Number.isSafeInteger(n))throw Error("last cap");
      const last=upper(n,i);if(last===i)return;
      dcount+=last-i;const qs=Math.floor(n/ps[i]);if(qs>maximumQ)maximumQ=qs;
      const lowerN=Number(lowProduct/a);
      if(!Number.isSafeInteger(lowerN))throw Error('lower terminal cap');
      if(!exact){for(let q=1;q<=qs;q++)qcount+=upper(Math.floor(n/q),i)-upper(Math.floor(lowerN/q),i);return;}
      for(let h=0;h<groups.length;h++){
        const r=Number(a%groups[h]);
        for(let j=6*h;j<6*h+6;j++)residues[j]=r%mods[j];
      }
      for(let q=1;q<=qs;q++){
        const limit=q===1?last:upper(Math.floor(n/q),i);
        const first=lowerN?upper(Math.floor(lowerN/q),i):i;
        qcount+=limit-first;
        if(first===limit)continue;
        for(let j=0;j<mods.length;j++)offsets[j]=wc*((residues[j]*q)%mods[j]);
        const wlo=first>>>5,whi=(limit-1)>>>5;
        for(let w=wlo;w<=whi;w++){
          let bits=-1;
          if(w===wlo)bits&=-1<<(first&31);
          if(w===whi&&(limit&31))bits&=-1>>>(32-(limit&31));
          for(let j=0;bits&&j<mods.length;j++)bits&=screens[j][offsets[j]+w];
          while(bits){
            const j=(w<<5)+31-Math.clz32(bits&-bits);
            bits&=bits-1;
            const d=4n*a*bs[j]*BigInt(q)+1n;
            roots++;
            const y=sqrt(d);
            if(y*y===d)hits.push({m:String((y-1n)/2n),factorProduct:String(a*bs[j]),q});
          }
        }
      }return;
    }
    for(let j=i;j<=ps.length-k;j++){if(mins[j][k]>cap)break;go(j+1,k-1,cap/bs[j],a*bs[j]);}
  }
  if(probe){
    const a=probe.reduce((v,p)=>v*BigInt(p),1n), i=upper(Math.max(...probe),0);
    go(i,1,B/a,a);
  }else{
    for(const [s,k,a] of starts)go(16,k,B/a,a);
  }
  if(!Number.isSafeInteger(dcount)||!Number.isSafeInteger(qcount))throw Error("count");
  return {upper:String(U),lowerExclusive:String(loValue),firstMask:fromMask,afterMask,possibleMasks:starts.length,
    minimumOther23:String(min23),minimumFull24:String(min24),primeCap,maxMultiple,
    supports:dcount,multiples:qcount,actualMaximumQ:maximumQ,exactSquareTests:roots,hits,mode:exact?"exhaustive":"weights"};
}
if(typeof process!=="undefined"&&process.argv[1]){
  const [low,high,first="0",after="65536",mode="exhaustive"]=process.argv.slice(2);
  if(!low||!high)throw Error("lowerExclusive upper firstMask afterMask exhaustive|weights");
  console.log(JSON.stringify(screenedComplementary(high,Number(first),Number(after),mode==="exhaustive",null,low),null,2));
}
