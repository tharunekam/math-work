function primeCubic(p,n24) {
  const mod=x=>((x%p)+p)%p;
  if(p<=31){const t=[];for(let z=0;z<p;z++)if(mod(z*z*z-z-n24)===0)t.push(z);return t;}
  const n=n24%p;
  const inv=x=>{let a=x,b=p,s=1,t=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}return mod(s);};
  const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a;};
  function gcd(a,b){
    while(b.length){
      const invB=inv(b[b.length-1]);
      while(a.length>=b.length){
        const shift=a.length-b.length,t=a[a.length-1]*invB%p;
        for(let i=0;i<b.length;i++)a[i+shift]=mod(a[i+shift]-t*b[i]);trim(a);
      }
      [a,b]=[b,a];
    }const l=inv(a[a.length-1]);return a.map(x=>x*l%p);
  }
  function mult(a,b){
    const [a0,a1,a2]=a,[b0,b1,b2]=b,t3=(a1*b2+a2*b1)%p,t4=a2*b2%p;
    return [(a0*b0+n*t3)%p,(a0*b1+a1*b0+t3+n*t4)%p,(a0*b2+a1*b1+a2*b0+t4)%p];
  }
  function power(a,k){let b=[1,0,0];while(k){if(k%2)b=mult(a,b);a=mult(a,a);k=Math.floor(k/2);}return b;}
  const poly=[mod(-n),p-1,0,1], xp=power([0,1,0],p);
  xp[1]=mod(xp[1]-1);
  const g=gcd(poly.slice(),trim(xp));
  if(g.length===1)return [];
  if(g.length===2)return [mod(-g[0])];
  // Split a degree-two or -three product of distinct linear factors.
  let rem=g, roots=[];
  for(let shift=0;rem.length>2 && shift<p;shift++){
    const proj=power([shift,1,0],(p-1)/2);proj[0]=mod(proj[0]-1);
    const h=gcd(rem.slice(),trim(proj));
    if(h.length===1||h.length===rem.length)continue;
    const complement=Array(rem.length-h.length+1).fill(0),a=rem.slice();
    for(let i=complement.length-1;i>=0;i--){const v=a[i+h.length-1];complement[i]=v;for(let k=0;k<h.length;k++)a[i+k]=mod(a[i+k]-v*h[k]);}
    const linear=h.length===2?h:complement;roots.push(mod(-linear[0]));rem=h.length===2?complement:h;
  }
  if(rem.length!==2)throw Error("finite-field split failed at "+p);
  roots.push(mod(-rem[0]));return roots;
}
function smoothBand(n,smallest,largest,primes,ratioLo,ratioHi){
 const N=24n*BigInt(n),Smin=BigInt(smallest),Smax=BigInt(largest),loN=Number(ratioLo),hiN=Number(ratioHi);
 if(!Number.isSafeInteger(n)||n<0||n>100000000||Smin<1n||Smax<Smin||!Number.isSafeInteger(loN)||!Number.isSafeInteger(hiN)||loN<0||hiN<loN||hiN>1000000)throw Error("invalid smooth band");
 const mod=(a,p)=>(a%p+p)%p,modn=(a,p)=>(a%p+p)%p;
 function inverse(a,m){let x=mod(a,m),y=m,u=1n,v=0n;while(y){const k=x/y;[x,y]=[y,x-k*y];[u,v]=[v,u-k*v];}if(x!==1n)throw Error("not coprime");return mod(u,m);}
 function isqrt(x){if(x<2n)return x;let d=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const e=(d+x/d)>>1n;if(e>=d)return d;d=e;}}
 const masks=[5,7,11,13,17,19,23,29,31,37,41,43,47,53].map(p=>{
   const sq=new Uint8Array(p);for(let k=0;k<p;k++)sq[k*k%p]=1;
   const A=Number(N%BigInt(p));
   const val=[-1,1].map(e=>Array.from({length:p},(_,s)=>Uint8Array.from({length:p},(_,x)=>
      s===0?1:sq[modn((x*x*x-x+e*A-2*s*(s*s-1))*6*s,p)])));
   return {p,P:BigInt(p),val};
 });
 const powers=primes.map(p0=>{
   if(p0>1000000||p0<2||!Number.isSafeInteger(p0))throw Error("small prime required");
   for(let d=2;d*d<=p0;d++)if(p0%d===0)throw Error("nonprime pool");
   const p=BigInt(p0),opts=[];let pk=p;
   let r=primeCubic(p0,Number(N)).map(BigInt);if(p===2n)r=r.filter(x=>x%2n);
   while(pk<=Smax&&r.length){
     opts.push([pk,r]);let next=[];
     if(pk>Smax/p)break;
     for(const a of r){
       const A=(a*a*a-a-N)/pk,D=mod(3n*a*a-1n,p);
       if(D)next.push(a+pk*mod(-A*inverse(D,p),p));
       else if(A%p===0n)for(let k=0n;k<p;k++)next.push(a+pk*k);
     }
     pk*=p;r=next;
   }return opts;
 });
 const stats={smoothJ:0,crtRoots:0,ratioSurvivors:0,exactSquareTests:0,witnesses:0},found=[];
 function check(s,roots){
  stats.smoothJ++;stats.crtRoots+=roots.length;
  const S24=Number(s%24n),parity=S24%2?0:1;
  const rows=masks.map(({P,val})=>{const v=Number(s%P);return [val[0][v],val[1][v]];});
  for(const root of roots)for(let ee=0;ee<2;ee++){
   const eps=ee?1n:-1n,x0=eps<0n?root:(s-root)%s,x24=Number(x0%24n);
   const constant=Number(mod((x0*x0*x0-x0+eps*N)/s-2n*(s*s-1n),24n));
   const phase=(3*x24*x24-1)%24,quadratic=3*x24*S24%24,cubic=S24*S24%24;
   const low=loN,high=x0===0n?hiN:hiN-1;
   for(let t0=0;t0<24;t0++){
    if((x24+t0*S24)%2===0||modn(constant+phase*t0+quadratic*t0*t0+cubic*t0*t0*t0,24)!==6*parity)continue;
    for(let t=low+modn(t0-low,24);t<=high;t+=24){
      const x=x0+s*BigInt(t);stats.ratioSurvivors++;
      let ok=true;for(let i=0;i<masks.length&&ok;i++)ok=rows[i][ee][Number(x%masks[i].P)];
      if(!ok)continue;
      const v=x*x*x-x+eps*N-2n*s*(s*s-1n),den=6n*s;
      if(v%den)throw Error("bad divisibility filter");const q=v/den;
      if(q<0n)continue;
      if(q%4n!==BigInt(parity))throw Error("bad square parity");
      stats.exactSquareTests++;
      const r=isqrt(q);if(r*r!==q||x>r-s)continue;
      const j=eps*s,z=-eps*x,a=(j+r-1n)/2n,b=(j-r-1n)/2n,c=(z-1n)/2n,pyr=v=>v*(v+1n)*(2n*v+1n)/6n;
      if(pyr(a)+pyr(b)+pyr(c)!==BigInt(n))throw Error("bad witness");
      const tuple=[a,b,c].sort((x,y)=>x<y?-1:x>y?1:0).map(String);stats.witnesses++;found.push(tuple);
    }
   }
  }
 }
 function visit(s,roots,start){
  if(s>=Smin)check(s,roots);
  for(let i=start;i<powers.length;i++)for(const [pk,r]of powers[i]){
    if(s*pk>Smax)break;
    const next=[],inv=inverse(s%pk,pk);
    for(const a of roots)for(const b of r)next.push(a+s*mod((b-a)*inv,pk));
    visit(s*pk,next,i+1);
  }
 }
 if(new Set(primes).size!==primes.length)throw Error("duplicate pool primes");
 visit(1n,[0n],0);
 return {n,minS:String(Smin),maxS:String(Smax),ratio:[loN,hiN],primes,stats,found};
}
const args=process.argv.slice(2);
if(args[0]==="--receipt"){
  const controls=[smoothBand(13527,1318702068n,1318702068n,[2,3,19,131,14717],7,16),smoothBand(7872,137541878n,137541878n,[2,131,524969],7,64)];
  const expected=[[["-5918869029","-5558772470","7237571096"]],[["-9350736697","3288122773","9213194818"]]];
  if(controls.some((c,i)=>JSON.stringify(c.found)!==JSON.stringify(expected[i])))throw Error("known original tuple missing");
  const searches=[
    smoothBand(8782,10n**12n,10n**17n,[2,3,19,29,43,67,131],7,64),
    smoothBand(8782,10n**17n+1n,10n**22n,[2,3,19,43,67,103,107],7,64)
  ];
  console.log(JSON.stringify({controls,searches},null,2));
}else{
  if(args.length!==6)throw Error("node smooth.mjs n minS maxS p1,p2,... minRatio maxRatio");
  console.log(JSON.stringify(smoothBand(Number(args[0]),BigInt(args[1]),BigInt(args[2]),args[3].split(",").map(Number),Number(args[4]),Number(args[5])),null,2));
}
