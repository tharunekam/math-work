// Exact nearest ratios for odd squarefree supports (or centres above 1/2).
// Run with node rational-neighbours.mjs a b rank; 64-bit primality is deterministic.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function fraction(a,b){const k=gcd(a<0n?-a:a,b);return [a/k,b/k]}
function power(a,k,m){let t=1n;while(k){if(k&1n)t=t*a%m;a=a*a%m;k>>=1n}return t}
function isPrime(n){
  const bases=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  if(n<2n)return false;
  if(n>=2n**64n)throw Error("Candidate exceeds deterministic primality range.");
  for(const p of bases){if(n%p===0n)return n===p}
  if(n<1600n)return true;
  let d=n-1n,s=0;while(d%2n===0n){d/=2n;s++}
  for(const a of bases){
    let y=power(a,d,n);if(y===1n||y===n-1n)continue;
    let pass=false;for(let j=1;j<s;j++){y=y*y%n;if(y===n-1n){pass=true;break}}
    if(!pass)return false;
  }
  return true;
}
function scan(a,b,rank){
  if(a<=0n||b<=a||2n*a<b||gcd(a,b)!==1n||rank<1)throw Error("unsupported centre/rank");
  const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
  let A=1n,d=1n,prev=2n;
  for(let i=1;i<rank;i++){
    let p=max(prev+1n,b*A/(b*A-a*d)+1n);while(!isPrime(p))p++;
    A*=p-1n;d*=p;prev=p;
  }
  const e=b*A-a*d;
  let lo=(b*A-1n)/e,hi=b*A/e+1n;
  while(lo>prev&&!isPrime(lo))lo--;
  while(!isPrime(hi))hi++;
  const halfLeft=lo>prev?fraction(b*A-e*lo,b*d*lo):null, halfRight=fraction(e*hi-b*A,b*d*hi);
  const [u,v]=halfLeft && halfLeft[0]*halfRight[1]>halfRight[0]*halfLeft[1]?halfLeft:halfRight;
  const nodes=Array(rank).fill(0), found=[];
  function walk(ps,A,d){
    const t=rank-ps.length,E=b*A-a*d;nodes[ps.length]++;
    if((E<0n?-E:E)*v<=b*d*u)throw Error("prior rank in window");
    if(E<0n)return;
    const last=ps.length?ps[ps.length-1]:2n;
    let low=last+1n, high=BigInt(t)*b*A*v/(E*v-b*d*u);
    if(t===1)low=max(low,(b*A*v+E*v+b*d*u-1n)/(E*v+b*d*u));
    if(t===2){
      low=max(low,b*A/E+1n);
      high=min(high,(b*A*v+b*d*u*high+b*b*d*A*u*high*(high-1n))/(E*v));
    }
    if(low%2n===0n)low++;
    for(let p=low;p<=high;p+=2n){if(!isPrime(p))continue;
      if(t>1)walk([...ps,p],A*(p-1n),d*p);
      else {const z=E*p-b*A;if(!z)throw Error("attained centre");
        const gap=fraction(z>0n?z:-z,b*d*p);if(gap[0]*v>u*gap[1])throw Error("window");
        found.push({side:z<0n?"left":"right",gap,support:[...ps,p]});}
    }
  }
  walk([],1n,1n);
  const extrema={};for(const side of ["left","right"]){const same=found.filter(w=>w.side===side);
    if(same.length){const g=same.reduce((a,w)=>a[0]*w.gap[1]<=w.gap[0]*a[1]?a:w.gap,same[0].gap);
      extrema[side]=same.filter(w=>w.gap[0]*g[1]===g[0]*w.gap[1]);}}
  return {centre:[a,b],rank,window:[u,v],nodes,witnesses:found.length,extrema};
}
function certify(a,b,r){
 const rows=[];let prev;
 const start=(a===1n&&b===2n)?3:2;
 for(let k=start;k<=r;k++){
  const row=scan(a,b,k);
  if(prev){
    for(const col of Object.values(prev.extrema))for(const ent of col)
      if(ent.gap[0]*row.window[1]<=row.window[0]*ent.gap[1])throw Error("shorter support needs enumeration");
  }else{
    const N=(a+1n)**(2n**BigInt(k-1));
    if(a*row.window[1]<=row.window[0]*b*(N-1n))throw Error("shorter support needs enumeration");
  }
  if(!row.extrema.left||!row.extrema.right)throw Error("two-sided seeds needed");
  rows.push(row);prev=row;
 }
 return JSON.stringify(rows,(k,v)=>typeof v==='bigint'?v.toString():v,2);
}

const [a,b,r]=process.argv.slice(2);
console.log(certify(BigInt(a),BigInt(b),Number(r)));
