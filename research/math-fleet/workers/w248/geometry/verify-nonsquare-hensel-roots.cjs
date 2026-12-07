function traceTests(limit) {
 const gcd=(a,b)=>b?gcd(b,a%b):a,mod=(x,n)=>(x%n+n)%n;
 function inv(a,m){let u=1,v=0;for(let h=m;h;){const q=Math.floor(a/h);[a,h]=[h,a%h];[u,v]=[v,u-q*v];}if(a!==1)throw Error('nonunit');return mod(u,m);}
 function root(q,a){const t=mod(4*a,q);return t+q*mod(-((t*t-8)/q)*inv(2*t,q),q);}
 let levels=0,branches=0,splitTests=0;
 for(let n=3;n<=limit;n+=2){const rs=[];
   for(let a=1;a<n;a++)if((2*a*a-1)%n===0){const t=root(n,a),b=BigInt(t);
     if((b*b-8n)%BigInt(n*n)!==0n)throw Error('Hensel');rs.push([a,Math.min(t,n*n-t)]);}
   if(rs.length){levels++;branches+=rs.length;}
   for(let q=2;q<n;++q){if(n%q||gcd(q,n/q)!==1)continue;
     const m=n/q,groups=new Map();for(const [a,t] of rs){const key=a%m;if(!groups.has(key))groups.set(key,[]);groups.get(key).push(t);}
     for(const list of groups.values()){if(list.filter(t=>2*t>=m*m).length<list.length/2)throw Error('CRT');++splitTests;}
   }
 }
 return {last:limit,admissibleLevels:levels,henselBranches:branches,conditionalCRTFamilies:splitTests};
}
console.log(JSON.stringify(traceTests(3000),null,2));
