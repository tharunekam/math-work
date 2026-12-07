function mod(x,p) {return ((x%p)+p)%p;}
function prime(p) {for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>=2;}
function power(a,n,p) {let r=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)r=r*a%p;return r;}
function plane(p) {
  if(!prime(p)||p%3!==2)throw Error("prime");
  const groups=Array.from({length:p},()=>[]), square=new Uint8Array(p), counts=new Uint32Array(p*p);
  for(let i=1;i<p;i++)square[i*i%p]=1;
  for(let a=0;a<p;a++)for(let b=a+1;b<p;b++)groups[(a*a%p*a+b*b%p*b)%p].push([a,b]);
  for(const group of groups)for(const [a,b] of group)for(const [c,e] of group) {
    if(a===c||a===e||b===c||b===e)continue;
    counts[mod(a+b-c-e,p)*p+mod(a*a+b*b-c*c-e*e,p)]++;
  }
  let minimum=p,maximum=0,checks=0;
  const inv2=power(2,p-2,p),inv3=power(3,p-2,p);
  for(let r=0;r<p;r++)for(let q=0;q<p;q++)if(r||q) {
    let total=0;
    if(r) {
      const inv=power(2*r%p,p-2,p);
      for(let S=0;S<p;S++) {
        const diff=mod(r*S-(r*r+q)*inv2,p);
        const Q=mod(r*r*inv3+S*(q-r*r)*inv,p),P=mod(Q+diff,p);
        total+=square[mod(S*S-4*P,p)]*square[mod((S-r)*(S-r)-4*Q,p)];
      }
    } else for(let Q=0;Q<p;Q++)total+=square[mod(-4*Q,p)]*square[mod(-4*(Q-q*inv2),p)];
    if(total!==counts[r*p+q])throw Error("discriminant count "+[p,r,q]);
    minimum=Math.min(minimum,total);maximum=Math.max(maximum,total);checks++;
  }
  return {p,checks,minimum,maximum};
}
function integerRow() {
  const p=1607,B=3*p,limit=38736,native=[];
  if(!prime(p)||p%3!==2)throw Error("native prime");
  for(let t=0;t<p;t++)native.push(B*B*(t*t%p*t%p)+B*(t*t%p)+t);
  const sorted=[...native].sort((a,b)=>a-b);
  let minGap=Infinity;
  for(let i=1;i<p;i++)minGap=Math.min(minGap,sorted[i]-sorted[i-1]);
  if(minGap<=limit)throw Error("short native gap");
  const pairs=[];
  for(let i=0;i<p;i++)for(let k=i+1;k<p;k++)pairs.push(native[i]+native[k]);
  pairs.sort((a,b)=>a-b);
  const filled=new Uint8Array(limit+1);
  for(let i=0;i<pairs.length;i++)for(let k=i+1;k<pairs.length&&pairs[k]-pairs[i]<=limit;k++)
    filled[pairs[k]-pairs[i]]=1;
  const offsets=[0];
  for(let d=1;d<=limit;d++)if(!filled[d])offsets.push(d);
  const R=10n,C=10n*R**BigInt(offsets.length+2),T=10n*BigInt(1+sorted[p-1]+limit);
  const pos=offsets.map((u,j)=>T*(C+R**BigInt(j))+BigInt(u));
  const neg=offsets.map((_,j)=>T*(C-R**BigInt(j)));
  for(let j=1;j<offsets.length;j++) {
    const d=Number(pos[j]+neg[j]-pos[0]-neg[0]);
    if(d!==offsets[j])throw Error("repair");
    filled[d]=1;
  }
  for(let d=1;d<=limit;d++)if(!filled[d])throw Error("missing "+d);
  return {prime:p,totalSites:p+2*offsets.length,limit,missingBeforeRepair:offsets.length-1,
    nativeProperPairs:pairs.length,minNativeGap:minGap};
}
const planes=[5,11,17,23,29,41,47,53,59,71,83,89,101,107,113].map(plane);
console.log(JSON.stringify({totalPlaneChecks:planes.reduce((n,r)=>n+r.checks,0),planes,integer:integerRow()}));
