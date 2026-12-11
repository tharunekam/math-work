// Exact integer audit: all modular products below 10^12 at the default bound.
function screen(limit) {
  const prime = new Uint8Array(limit+2); prime.fill(1,2);
  for(let d=2;d*d<=limit+1;d++)if(prime[d])for(let v=d*d;v<=limit+1;v+=d)prime[v]=0;
  function factors(n){let r=[];for(let d=2;d*d<=n;d++)if(n%d===0){r.push(d);while(n%d===0)n/=d}if(n>1)r.push(n);return r}
  function group(p,gens){const seen=new Set([1]),a=[1];for(let i=0;i<a.length;i++)for(const g of gens){let v=(a[i]*g)%p;if(!seen.has(v)){seen.add(v);a.push(v)}}return a.sort((a,b)=>a-b)}
  function collision(p,M){const seen=new Map();for(const a of M)for(const b of M)if(a!==b){let d=(a-b+p)%p;let prev=seen.get(d);if(prev)return {a,b,c:prev[0],d:prev[1],difference:d};seen.set(d,[a,b])}return null}
  const result={limit,fields:0,congruence:0,order2:0,fullOrbit:0,sidon:0,rows:[]};
  for(let p=3;p<=limit;p+=2)if(prime[p]){
    let powers=[];for(let q=p;q<=limit;q*=p)if(q>=5){result.fields++;if(q%8===7){result.congruence++;powers.push(q)}}
    if(!powers.length)continue;
    let r=1,v=2;while(v!==1&&r*(r-1)<=p-1){v=v*2%p;r++}
    if(r*(r-1)>p-1)continue;
    for(const q of powers){
      result.order2++;let gens=factors(q+1),M=group(p,gens),r=M.length;
      if(r*(r-1)>p-1)continue;
      result.fullOrbit++;let witness=collision(p,M);
      if(witness===null)result.sidon++;
      result.rows.push({q,p,r,gens,witness});
    }
  }
  result.rows.sort((a,b)=>a.q-b.q);
  return result;
}
const limit=Number(process.argv[2]||1000000);
if(!Number.isSafeInteger(limit)||limit<5||limit>1000000)throw Error('bound must be 5..1000000');
console.log(JSON.stringify(screen(limit),null,2));
