function replay(){
  const check=(x)=>{if(!x)throw Error("check failed")};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
  const mod=(a,m)=>(a%m+m)%m;
  const mp=(a,e,m)=>{let v=1n;a=mod(a,m);while(e){if(e%2n)v=v*a%m;a=a*a%m;e/=2n}return v};
  const fs=(n)=>{const a=[];for(let d=2n;d*d<=n;d++){if(n%d)continue;let e=0n;do{n/=d;e++}while(n%d===0n);a.push([d,e])}if(n>1n)a.push([n,1n]);return a};
  const tau=(n)=>fs(n).reduce((v,[p,e])=>v*(e+1n),1n);
  const prime=n=>n>1n&&fs(n).length===1&&fs(n)[0][1]===1n;
  const L=12252240n,m=L/2n,e=19n**2n*23n*29n*31n,p=6393083n;
  const phi=fs(m).reduce((v,[q,a])=>v*q**(a-1n)*(q-1n),1n);
  let a=0n; // independently find the unique unit root by exhaustive modular check is unnecessary: inverse by extended Euclid
  let r0=phi,r1=e,s0=0n,s1=1n;
  while(r1){let q=r0/r1;[r0,r1]=[r1,r0-q*r1];[s0,s1]=[s1,s0-q*s1]}
  const inv=mod(s0,phi);a=mp(-e,inv,m);
  check(prime(p)&&[19n,23n,29n,31n].every(prime));check(gcd(e,m*phi)===1n&&p%m===a&&mp(p,e,m)===mod(-e,m));check(tau(e)===24n&&2n**tau(e)>2n*e+4n);
  const lines=["example "+[L,m,e,p,phi,inv,a,mp(p,e,m),tau(e),2n**tau(e),2n*e+4n].join(" ")];
  for(let t=0n;t<7n;t++){let h=e*19n**t;check(tau(h)===8n*(3n+t)&&2n**tau(h)>2n*h+4n&&gcd(h,m*phi)===1n)}
  lines.push("explicit_family_checks 7");
  let count=0;
  for(const b of [3n,5n,7n,11n,13n])for(let d=1n;d<16n;d+=2n){if(b**d>10000000000n)continue;for(const sign of [-1n,1n]){const v=b**d+sign,f=fs(v);check(f.reduce((v,[q,a])=>v*q**a,1n)===v&&f.every(([q])=>prime(q)));check(BigInt(f.length)>=tau(d)&&tau(v)>=2n**tau(d));count++}}
  lines.push("actual_factor_checks "+count);
  let ties=[];for(let j=1n;j<2n*tau(L)-1n;j++){const v=2n*tau(gcd(j,L));check(v<=j+2n);if(v===j+2n)ties.push(Number(j))}
  check(ties.join(",")==="2,4,6");
  lines.push("paired_ties ["+ties.join(", ")+"] tested_shifts "+(2n*tau(L)-2n));
  return lines.join("\n")+"\n";
}
console.log(replay().trimEnd());
