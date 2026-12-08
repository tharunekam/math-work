function extremalPrimePairs(indices){
 function gcd(a,b){while(b){const v=a%b;a=b;b=v}return a<0n?-a:a}
 function pow(a,e,n){let s=1n;while(e){if(e&1n)s=s*a%n;a=a*a%n;e>>=1n}return s}
 const bound=12000,perms=[],mark=new Uint8Array(bound+1);for(let i=2;i<=bound;i++)if(!mark[i]){perms.push(BigInt(i));if(i*i<=bound)for(let j=i*i;j<=bound;j+=i)mark[j]=1}
 function probable(n){if(n<2n)return false;for(let i=0;i<32;i++){const q=perms[i];if(n===q)return true;if(n%q===0n)return false}let d=n-1n,r=0;while(d%2n===0n){d/=2n;r++}
 for(const a of [2n,3n,5n,7n,11n,13n,17n,19n]){let x=pow(a,d,n),j=0;if(x===1n||x===n-1n)continue;for(;j<r-1&&x!==n-1n;j++)x=x*x%n;if(x!==n-1n)return false}return true}
 function cut(n){for(const cc of [1n,3n,5n]){let y=2n,k=1,mod=1n,g=1n;while(g===1n&&k<=1024){const x=y;for(let j=0;j<k;j++)y=(y*y+cc)%n;for(let j=0;j<k&&g===1n;j+=64){const chunk=Math.min(k-j,64);for(let v=0;v<chunk;v++){y=(y*y+cc)%n;mod=mod*(x-y)%n}g=gcd(mod,n)}k*=2}if(g>1n&&g<n)return g}return null}
 const tree=new Map,failed=new Set;function cert(n){
  if(n===2n)return true;if(tree.has(n))return true;if(failed.has(n)||!probable(n))return false;
  let u=n-1n,fs=new Map;function add(q){fs.set(q,(fs.get(q)||0)+1)}
  for(const q of perms){if(q*q>u)break;while(u%q===0n){add(q);u/=q}}
  function rest(v){if(v===1n)return true;if(probable(v)){add(v);return true}const q=cut(v);return !!q&&rest(q)&&rest(v/q)}
  if(!rest(u)){failed.add(n);return false}const rows=[];for(const [q,e]of fs){if(!cert(q)){failed.add(n);return false}let a=2n;while(a<1000n&&(pow(a,n-1n,n)!==1n||gcd(pow(a,(n-1n)/q,n)-1n,n)!==1n))a++;if(a===1000n)return false;rows.push([q.toString(),e,a.toString()])}
  tree.set(n,rows);return true}
 const fib=[0n,1n];for(let i=2;i<=2*Math.max(...indices)+6;i++)fib.push(fib[i-1]+fib[i-2]);const result=[];
 for(const t of indices){if(t<9||t%3===0)throw Error('odd displacement cannot be an odd prime residual');const y=fib[2*t+5]+1n,x=fib[2*t+2]+fib[t+3]**2n,d=y-x;if(d!==fib[t]**2n+1n||d%2n)throw Error('identity');const sign=d%3n===1n?1n:-1n;
 let m=(y+1n)/2n;if(!(m%2n))m++;let checked=0,primePairs=0;for(;checked<1000000;checked++,m+=2n){const p=m*m+sign*d;if(!probable(m)||!probable(p))continue;primePairs++;if(!cert(m)||!cert(p))continue;
 const h=sign===1n?y:x,v=sign===1n?x:y;if(h>2n*m||m*m+h!==p+v)throw Error('shell');let subset=new Set;function take(n){if(n===2n||subset.has(n))return;subset.add(n);for(const [q]of tree.get(n))take(BigInt(q))}take(m);take(p);
 result.push({t,x:String(x),y:String(y),d:String(d),m:String(m),p:String(p),h:String(h),v:String(v),sign:Number(sign),original:h===y?[2*t+5,2]:[2*t+2,t+3],alternative:v===y?[2*t+5,2]:[2*t+2,t+3],tried_odd_roots:checked+1,probable_pairs_examined:primePairs,lucas:Object.fromEntries([...subset].sort((a,b)=>a<b?-1:1).map(j=>[String(j),tree.get(j)]))});break}
 if(checked===1000000)throw Error('no certified pair within bounded search for t='+t)}
 return result
}
if(require.main===module)console.log(JSON.stringify(extremalPrimePairs(process.argv.slice(2).map(Number))));
