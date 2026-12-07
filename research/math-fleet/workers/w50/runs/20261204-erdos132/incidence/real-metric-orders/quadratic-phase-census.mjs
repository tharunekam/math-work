function candidates(n){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function squarefree(v){let r=1;for(let q=2;q*q<=v;q++)if(v%q===0){let e=0;while(v%q===0){v/=q;++e}if(e%2)r*=q}return r*v}
  function largest(v){let r=1;for(let q=2;q*q<=v;q++)while(v%q===0){r=q;v/=q}return Math.max(r,v)}
  const rows=[];
  for(let s=1;2*s+1<=n;s+=2)for(let t=s;2*t+1<=n;t+=2){
    if((s+t)%4||gcd(s,t)!==1||3*largest(s*t)+2>n)continue;
    const a=(s+t)/4,b=(t-s)/2;if(gcd(a,b)!==1||b===0||a===b)continue;
    rows.push({s,t,a,abs_b:b,area_class:squarefree(s*t)})
  }return rows
}

console.log(JSON.stringify([16,17,22,23,35,50,51,55,75,100].map(n=>({n,candidates:candidates(n)})),null,2));
