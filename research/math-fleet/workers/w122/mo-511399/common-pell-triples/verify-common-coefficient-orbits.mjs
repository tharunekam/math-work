function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
function sector(B,k,s) {
  if (B<2n || k<1n || s<k+2n || s*s!==1n+B*k*k) throw Error("invalid sector");
  const W=(B-1n)*k, u=(s-k)**2n-1n, v=(s+k)**2n-1n;
  if (u*v!==k*k*(W*W-4n)) throw Error("norm");
  return {B,k,s,W,u,v};
}
function coefficients({B,W},bound) {
  const out=[0n];
  for (let next of [1n,B]) {
    let prev=0n;
    while (next<=bound) {
      out.push(next);
      [prev,next]=[next,(W*W-2n)*next-prev+B+1n];
    }
  }
  return out.sort((a,b)=>a>b?1:a<b?-1:0);
}
function signedRootOrbit({B,k,W,u,v},bound) {
  const out=[0n];
  for (const sign of [-1n,1n]) {
    let p=1n,q=1n;
    for(;;) {
      const P=W*p+sign*(u/k)*q, Q=sign*(v/k)*p+W*q;
      if(P%2n||Q%2n) throw Error("nonintegral root");
      p=P/2n; q=Q/2n;
      if ((p*p-1n)%u) throw Error("nonintegral coefficient");
      const c=(p*p-1n)/u;
      if(q*q!==1n+v*c) throw Error("root norm");
      if(c>bound)break;
      out.push(c);
    }
  }
  return out.sort((a,b)=>a>b?1:a<b?-1:0);
}
function same(a,b) { return a.length===b.length&&a.every((x,i)=>x===b[i]); }
function check(){
  let ordinary=0, direct=0, hits=0, long=0, large=0;
  for(let n=3;n<=600;n++)for(let j=1;j<=n-2;j++){
    if((n*n-1)%(j*j))continue;
    const B=(n*n-1)/(j*j);
    if(B<2)continue;
    const row=sector(BigInt(B),BigInt(j),BigInt(n));
    const cap=10000n;
    let found=[];
    for(let c=0n;c<=cap;c++){
      if(square(1n+row.u*c)&&square(1n+row.v*c))found.push(c);
      direct++;
    }
    if(!same(found,coefficients(row,cap)))throw Error("direct comparison");
    hits+=found.length;ordinary++;
  }
  for(let t=2n;t<=52n;t++){
    const row=sector(t*t+2n,t,t*t+1n);
    const cap=10n**200n;
    const pos=coefficients(row,cap),check=signedRootOrbit(row,cap);
    if(!same(pos,check))throw Error("root orbit comparison");
    const {B,W}=row;
    if(pos.indexOf(1n+B*(W*W-1n))<0||pos.indexOf(W*W+B-1n)<0)throw Error("quartic section");
    large+=pos.length;long++;
  }
  return {directParameters:ordinary,directCoefficientTests:direct,directMatches:hits,quarticParameters:long,entriesThrough10pow200:large};
}
function weighted(a,b,k,r) {
  const W=(b-a)*k, u=(a+b)*k*k-2n*r*k,v=u+4n*r*k;
  if(a<=0n||a>=b||k<1n||r*r!==1n+a*b*k*k||W<=2n||u<=0n)throw Error("bad data");
  const top=r*u-k*(W-2n),bot=k*(W-2n)*u;
  const cap=top<=0n?0n:top/bot;
  return {a,b,k,r,W,u,v,cap};
}
function weightedOrbit(row,bound){
  const {a,b,k,r,W,u,v,cap}=row;
  const pool=new Set(),seeds=[];
  for(let c=0n;c<=cap;c++){
    let p0=isqrt(1n+u*c),q0=isqrt(1n+v*c);
    if(p0*p0!==1n+u*c||q0*q0!==1n+v*c)continue;
    seeds.push(c);
    for(const sign of [-1n,1n]){
      let p=p0,q=q0,curr=c,prev=c;
      for(let j=0;;j++){
        if(curr<=bound)pool.add(curr);
        if(curr>bound&&curr>prev)break;
        const P=W*p+sign*(u/k)*q,Q=W*q+sign*(v/k)*p;
        if(P%2n||Q%2n)throw Error("bad parity");
        p=P/2n;q=Q/2n;
        if((p*p-1n)%u)throw Error("bad chart");
        [prev,curr]=[curr,(p*p-1n)/u];
        if(curr<0n||q*q!==1n+v*curr)throw Error("norm mismatch");
      }
    }
  }
  return {seeds,values:[...pool].sort((a,b)=>a<b?-1:a>b?1:0)};
}
function checkWeighted(){
  let fields=0,tests=0,matches=0,nonzeroCaps=0,nonzeroSeeds=0,wide=null;
  for(let a=1;a<=80;a++)for(let b=a+1;b<=300;b++)for(let k=1;k<=35;k++){
    let rad=1+a*b*k*k,r=Math.floor(Math.sqrt(rad));
    if(r*r!==rad||(b-a)*k<=2)continue;
    const row=weighted(BigInt(a),BigInt(b),BigInt(k),BigInt(r));
    if(row.cap>0n)nonzeroCaps++;
    const cap=3000n,check=weightedOrbit(row,cap),direct=[];
    for(let c=0n;c<=cap;c++){tests++;if(square(1n+row.u*c)&&square(1n+row.v*c))direct.push(c)}
    if(!same(direct,check.values))throw Error("weighted direct square comparison");
    matches+=direct.length;fields++;
    if(check.seeds.length>1){nonzeroSeeds++;if(!wide||row.cap>BigInt(wide.cap))wide={a,b,k,r,cap:String(row.cap),seeds:check.seeds.map(String),values:check.values.map(String)}}
  }
  return {fields,tests,matches,nonzeroCaps,nonzeroSeeds,wide};
}
const sample=weighted(323n,360n,1n,341n);
const twoSeeds=weightedOrbit(sample,1000000n);
if(!same(twoSeeds.seeds,[0n,3n]))throw Error("weighted two-seed sector");
const out={firstWeightOne:check(),weighted:checkWeighted(),twoSeedExample:{a:323,b:360,k:1,r:341,u:1,v:1365,cap:8,seeds:twoSeeds.seeds.map(String),throughMillion:twoSeeds.values.map(String)}};
console.log(JSON.stringify(out,null,2));
