function allOrders(rows, earlier){
 const hi=Math.max(...rows.map(r=>r[0]))+3,table=new Uint8Array(hi+1);table.fill(1,2);
 for(let k=2;k*k<=hi;k++)if(table[k])for(let j=k*k;j<=hi;j+=k)table[j]=0;
 const primes=[];for(let k=2;k<=hi;k++)if(table[k])primes.push(k);
 const tree=new Map;
 function power(g,e,n){let a=BigInt(g),b=BigInt(e),mod=BigInt(n),r=1n;for(;b;b/=2n,a=a*a%mod)if(b%2n)r=r*a%mod;return r}
 function factor(n){const ps=[];for(const p of primes){if(p*p>n)break;while(n%p===0){ps.push(p);n/=p}}if(n>1)ps.push(n);return ps}
 function certify(n){if(tree.has(n))return true;if(n<=10000){if(!table[n])return false;tree.set(n,[n,0,[]]);return true}const ps=factor(n-1),un=[...new Set(ps)];
  if(!un.every(certify)||ps.reduce((a,b)=>a*b,1)!==n-1)return false;
  for(let g=2;g<300;g++){if(power(g,n-1,n)!==1n)return false;if(un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}}
  for(let g=300;g<n;g++)if(power(g,n-1,n)===1n&&un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}return false}

 for(const [m,list] of rows){if(!certify(m)||list.length!==4||list.some((q,i)=>q[0]!==i||!certify(q[3])))throw Error("missing true positive prime or root "+m)}
 for(const [m,p,a,b] of earlier){if(!certify(p)||a[0]===b[0])throw Error('earlier witness '+m)}
 return [...tree.values()]
}
module.exports={allOrders};
