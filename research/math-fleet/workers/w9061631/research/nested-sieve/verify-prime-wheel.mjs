function buildWheel(P,base) {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function divisors(n){const a=[];for(let i=1;i*i<=n;i++)if(n%i===0){a.push(i);if(i*i!==n)a.push(n/i);}return a.sort((a,b)=>a-b);}
  const T=P/5,offsets=divisors(T).filter(f=>f%5===4);
  let classes=0;
  const records=[],missing=[[],[],[]],counts=[0,0,0,0];
  for(let r=1;r<P;r+=base){
    if(gcd(r,P)!==1)continue;
    classes++;
    const choices=[null,null],shared=[];
    for(const f of offsets){
      if(f>2*r)continue;
      const x=(r+f)/5,G=gcd(x,T/f),h=x/G,t=T/G;
      if(f>2*r||5*G*h!==r+f||5*G*t!==P||t%f)throw Error("invalid affine parameters");
      const candidates=[];
      for(const u of divisors(G))for(const flag of [0,1])candidates.push([u,flag,u*(flag?h:1)]);
      const hits=[null,null];
      for(const [u,ua,u0] of candidates)for(const [v,va,v0] of candidates)
        for(let j=0;j<2;j++)if(!hits[j]&&(u0+(j?r:1)*v0)%f===0) {
          hits[j]=[f,G,u,ua,v,va];
          for(const k of [0,1,2,31,195,6001]){
            const N=BigInt(r)+BigInt(P)*BigInt(k),X=BigInt(G)*BigInt(h+t*k);
            const a=BigInt(u)*BigInt(ua?h+t*k:1),b=BigInt(v)*BigInt(va?h+t*k:1);
            if(5n*X-N!==BigInt(f)||5n*X>3n*N||X%a||X%b||(a+(j?N:1n)*b)%BigInt(f))throw Error("lift failed");
          }
        }
      if(hits[0]&&hits[1])shared.push(f);
      for(let j=0;j<2;j++)if(hits[j]&&!choices[j])choices[j]=hits[j];
    }
    for(let j=0;j<2;j++){if(choices[j])counts[j]++;else missing[j].push(r);}
    if(choices[0]&&choices[1])counts[2]++;
    if(choices[0]||choices[1])counts[3]++;else missing[2].push(r);
    records.push({r,choices,commonOffsets:shared});
  }
  return {period:P,baseProgression:base,classes,offsets,counts,missing,records};
}
const P=Number(process.argv[2] || 278460);
console.log(JSON.stringify(buildWheel(P,P===1260?5:1260),null,2));
