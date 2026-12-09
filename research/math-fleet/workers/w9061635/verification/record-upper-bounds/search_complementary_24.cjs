function complementary(high, fromMask=0, afterMask=65536, exact=false) {
  const U=BigInt(high), B=U*(U+1n), primeSeed=[];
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
  const mods=[157,163,167,173,179,181],modBig=BigInt(mods.reduce((a,p)=>a*p,1));
  const tables=mods.map(p=>{const b=new Uint8Array(p);for(let j=0;j<p;j++)b[j*j%p]=1;return b;});
  function upper(x,lo){let hi=ps.length;while(lo<hi){const m=(lo+hi)>>>1;if(ps[m]<=x)lo=m+1;else hi=m;}return lo;}
  function sqrt(x){let v=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const y=(v+x/v)>>1n;if(y>=v)return v;v=y;}}
  function go(i,k,cap,a){
    if(k===1){
      const n=Number(cap);if(!Number.isSafeInteger(n))throw Error("last cap");
      const last=upper(n,i);if(last===i)return;
      dcount+=last-i;const qs=Math.floor(n/ps[i]);if(qs>maximumQ)maximumQ=qs;
      if(!exact){for(let q=1;q<=qs;q++)qcount+=upper(Math.floor(n/q),i)-i;return;}
      const residue=Number(a%modBig),r=mods.map(p=>residue%p);
      for(let j=i;j<last;j++){const p=ps[j],h=Math.floor(n/p);qcount+=h;
        for(let q=1;q<=h;q++){const x=4*p*q;
          if(!tables[0][(r[0]*x+1)%157]||!tables[1][(r[1]*x+1)%163]||!tables[2][(r[2]*x+1)%167]||
             !tables[3][(r[3]*x+1)%173]||!tables[4][(r[4]*x+1)%179]||!tables[5][(r[5]*x+1)%181])continue;
          const d=BigInt(x)*a+1n;if(d%16n>9n)continue;roots++;
          const y=sqrt(d);if(y*y===d)hits.push({m:String((y-1n)/2n),factorProduct:String(a*bs[j]),q});
        }
      }return;
    }
    for(let j=i;j<=ps.length-k;j++){if(mins[j][k]>cap)break;go(j+1,k-1,cap/bs[j],exact?a*bs[j]:1n);}
  }
  for(const [s,k,a] of starts)go(16,k,B/a,exact?a:1n);
  if(!Number.isSafeInteger(dcount)||!Number.isSafeInteger(qcount))throw Error("count");
  return {upper:String(U),firstMask:fromMask,afterMask,possibleMasks:starts.length,
    minimumOther23:String(min23),minimumFull24:String(min24),primeCap,maxMultiple,
    supports:dcount,multiples:qcount,actualMaximumQ:maximumQ,exactSquareTests:roots,hits,mode:exact?"exhaustive":"weights"};
}
if (typeof process !== "undefined" && process.argv[1]) {
  const [upper,first="0",after="65536",mode="exhaustive"] = process.argv.slice(2);
  if (!upper || !["exhaustive","weights"].includes(mode)) throw Error("upper firstMask afterMask exhaustive|weights");
  console.log(JSON.stringify(complementary(upper,Number(first),Number(after),mode==="exhaustive"),null,2));
}
