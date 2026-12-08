function buildPack(base,d,k) {
  const top=base+(k-1)*d;
  const composite=new Uint8Array(top+1);composite[0]=composite[1]=1;
  for(let p=2;p*p<=top;p++)if(!composite[p])for(let j=p*p;j<=top;j+=p)composite[j]=1;
  const f=[0,1];while(f.at(-1)<=top)f.push(f.at(-1)+f.at(-2));
  const shifts=[];for(let s=2;f[s]<top;s++)for(let t=2;f[t]**2<top;t++)if((f[s]&1)||(f[t]&1))shifts.push([f[s]+f[t]**2,s,t]);
  const rows=[];let min=Infinity,max=0,total=0;const primes=new Set;
  for(let j=0;j<k;j++){
    const n=base+j*d,seen=new Set,es=[];
    for(const [x,s,t] of shifts){const p=n-x;if(p>=3&&(p&1)&&!composite[p]){es.push([p,s,t]);seen.add(p)}}
    let best=[];
    for(let salt=0;salt<30;salt++){
      const score=(r)=>((Math.imul(r[0],(2*salt+1)*524287)^Math.imul(r[1]+r[2]*137,15485863+2*salt))>>>0);
      es.sort((a,b)=>score(a)-score(b));
      const u=new Set,v=new Set,w=new Set,acc=[];
      for(const e of es){if(u.has(e[0])||v.has(e[1])||w.has(e[2]))continue;u.add(e[0]);v.add(e[1]);w.add(e[2]);acc.push(e)}
      if(acc.length>best.length)best=acc;
    }
    for(const p of seen){if(primes.has(p))throw Error("shared prime");primes.add(p)}
    min=Math.min(min,best.length);max=Math.max(max,best.length);total+=best.length;
    rows.push({j,n,full_primes:seen.size,matching:best});
  }
  return {base,step:d,length:k,end:top,full_distinct_primes:primes.size,minimum_constructed_matching:min,maximum_constructed_matching:max,total_constructed_matching:total,rows};
}
if(require.main===module)console.log(JSON.stringify(buildPack(1018081,10291,1024)));
module.exports={buildPack};
