export function independentPock(proofs){
  const done=new Set(),small=new Set(),active=new Set();
  const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r}return a<0n?-a:a};
  const pow=(a,k,m)=>{let r=1n;while(k>0n){if(k%2n)r=r*a%m;a=a*a%m;k=k/2n}return r};
  function test(s){if(done.has(s))return;if(active.has(s))throw Error("recursive cycle");active.add(s);const rec=proofs[s],n=BigInt(s);
    if(n<2n||String(n)!==s||!rec)throw Error("bad prime candidate "+s);
    if(rec.small){for(let d=2n;d*d<=n;d++)if(n%d===0n)throw Error("composite leaf "+s);small.add(s);}
    else {let F=1n;const qs=new Set();for(const [key,e,as] of rec.factors){const q=BigInt(key),a=BigInt(as);if(q>=n||qs.has(key)||!Number.isSafeInteger(e)||e<1||a<1n||a>=n)throw Error("Pocklington schema "+s);
      qs.add(key);test(key);F*=q**BigInt(e);if(pow(a,n-1n,n)!==1n||gcd(pow(a,(n-1n)/q,n)-1n,n)!==1n)throw Error("Pocklington witness "+s);}
      if((n-1n)%F||F*F<=n)throw Error("insufficient certified factor "+s);}
    active.delete(s);done.add(s);
  }
  for(const key of Object.keys(proofs))test(key);
  return{all_verified:done.size,trial_division_leaves:small.size,Pocklington_nodes:done.size-small.size,largest_bits:Math.max(...Array.from(done,x=>BigInt(x).toString(2).length))};
}
