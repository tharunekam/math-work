function candidates(roots){const primes=[];for(let i=2;i<=3000;i++)if(primes.every(q=>q*q>i||i%q))primes.push(i);
 function power(a,d,n){let v=1n;while(d){if(d&1n)v=v*a%n;a=a*a%n;d>>=1n}return v}
 function mr(n){let d=n-1n,r=0;while(d%2n===0n){d/=2n;r++}for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){let x=power(a,d,n);if(x===1n||x===n-1n)continue;let j=0;for(;j<r-1&&x!==n-1n;j++)x=x*x%n;if(x!==n-1n)return false}return true}
 let f=[0n,1n],H=10n**42n;while(f.at(-1)<=2n*H)f.push(f.at(-1)+f.at(-2));const v=[];for(let s=2;f[s]<=H;s++)for(let t=2;f[s]+f[t]*f[t]<=H;t++){const z=f[s]+f[t]**2n;if(z%2n!==1n||z===11n)continue;v.push([z,s,t])}v.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]-b[1]);
 return roots.map((row,idx)=>{let m=BigInt(row.m),n=m*m+11n,record=[],last=0n,k=0;for(const [val,s,t]of v){if(val===last)continue;last=val;k++;let p=n-val;if(primes.some(q=>p%BigInt(q)===0n)||!mr(p))continue;record.push({p:String(p),s,t,v:String(val),ordinal:k});if(record.length===2)break}if(!record.length)throw Error("no candidate");return {idx,root:row.m,probable_only:record}})}

if(require.main===module)console.log(JSON.stringify(candidates(require('./proth-roots.json'))));
