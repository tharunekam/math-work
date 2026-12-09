function verifyMixed(period, coords) {
  const fail=(msg)=>{throw Error(msg)};
  if(!Number.isSafeInteger(period)||period<=0||period%3!==0)fail("bad period");
  function eg(a,b){if(!b)return [a,1n,0n];const [g,u,v]=eg(b,a%b);return [g,v,u-a/b*v]}
  const mod=(x,m)=>(x%m+m)%m;let M=1n,A=0n;
  const factors=coords.map(pair=>BigInt(pair[0]));
  for(const [qn,rn] of coords){const q=BigInt(qn),r=BigInt(rn);
    if(q<3n||q%2n===0n||r<0n||r>=q)fail("coordinate range");
    for(let i=3n;i*i<=q;i+=2n)if(q%i===0n)fail("factor not prime");
    const [g,u]=eg(M,q);if(g!==1n)fail("repeated prime");
    A+=M*mod((r-A)*u,q);M*=q;
  }
  const f=[0n,1n];for(let i=2;i<=4*period+16;i++)f.push((f[i-1]+f[i-2])%M);
  if(f[period]!==0n||f[period+1]*f[period+1]%M!==1n)fail("period not projective");
  if(f[2*period]!==0n||f[2*period+1]!==1n)fail("period not exact return");
  const z=f[period+1],hist={}, exceptional=[],units=[];
  const observe=(d,key)=>{const x=mod(A-d,M),h=eg(x,M)[0];if(h===1n)units.push(key);if(factors.includes(x))exceptional.push([key,String(x)]);hist[String(h)]=(hist[String(h)]||0)+1;};
  for(const d of [9,14,17,22,30,59])observe(BigInt(d),"small-"+d);
  const as=t=>(f[t]*f[t]+f[2*t-1])%M,bs=t=>(f[t]*f[t]+f[2*t-3])%M;
  for(let t=6;t<6+period;t++){if(as(t)!==as(t+period)||bs(t)!==bs(t+period))fail("shift period");observe(as(t),"A-"+t);if(t%3===1)observe(bs(t),"B-"+t);}
  return {period,coords,modulus:String(M),residue:String(A),scalar:String(z),full_fibonacci_return:2*period,sample_entries:6+period+period/3,unit_classes:units,exceptional_prime_classes:exceptional,gcd_histogram:hist};
}

const rows = [[120,[[3,0],[5,2],[7,1],[11,3],[23,2],[31,26],[41,18],[61,47],[241,56],[2161,1815],[2521,496]]],[240,[[3,0],[5,2],[7,1],[11,3],[23,2],[31,26],[41,18],[47,17],[61,9],[241,56],[1103,221],[1601,688]]],[360,[[3,0],[5,2],[7,1],[11,3],[17,3],[19,2],[23,17],[31,26],[41,0],[61,53],[107,30],[181,136],[241,39]]],[480,[[3,0],[5,2],[7,1],[11,3],[23,2],[31,8],[41,0],[47,38],[61,59],[241,125]]]];
const results = rows.map(([period, coords]) => verifyMixed(period, coords));
if (results.some(r => r.unit_classes.length || r.exceptional_prime_classes.length)) throw Error("uncovered prime class");
console.log(JSON.stringify(results, null, 2));
