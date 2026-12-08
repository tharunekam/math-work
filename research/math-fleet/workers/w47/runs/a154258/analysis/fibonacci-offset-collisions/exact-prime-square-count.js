function isqrt(x){
 if(x<2n)return x;
 let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));
 for(;;){const b=(a+x/a)/2n;if(b>=a)return a;a=b}
}
function offsetEvents(H){
 const f=[0n,1n];while(f.at(-1)<=H)f.push(f.at(-1)+f.at(-2));
 const count=new Map();
 for(let j=2;f[j]**2n+1n<=H;j++)for(let i=2;i<f.length;i++){
  const u=f[i]+f[j]**2n;if(u>H)break;if((f[i]|f[j])&1n)count.set(u,(count.get(u)||0)+1)}
 return [...count].sort((a,b)=>a[0]<b[0]?-1:1)
}
function primeCounts(maximum){
 const cap=Math.max(100000,Math.ceil(Math.sqrt(maximum))+100);
 const composite=new Uint8Array(cap+1),pi=new Uint32Array(cap+1),pr=[];
 for(let n=2;n<=cap;n++){if(!composite[n]){pr.push(n);if(n*n<=cap)for(let m=n*n;m<=cap;m+=n)composite[m]=1;}pi[n]=pr.length;}
 const width=32768,depth=80,table=[Uint32Array.from({length:width},(_,i)=>i)];
 for(let k=1;k<=depth;k++){const prev=table.at(-1),d=pr[k-1],cur=new Uint32Array(width);
  for(let n=0;n<width;n++)cur[n]=prev[n]-prev[Math.floor(n/d)];table.push(cur);}
 function root(n,k){let a=Math.floor(Math.pow(n,1/k));while((a+1)**k<=n)a++;while(a**k>n)a--;return a;}
 function phi(n,s){if(!n||!s)return n;if(s<=depth&&n<width)return table[s][n];
  if(n<=cap&&pr[s-1]>=n)return 1;
  if(n<=cap&&pr[s-1]*pr[s-1]>=n)return pi[n]-s+1;
  return phi(n,s-1)-phi(Math.floor(n/pr[s-1]),s-1);}
 const memo=new Map();
 function count(n){if(n<=cap)return pi[n];if(memo.has(n))return memo.get(n);
  const a=count(root(n,4)),b=count(root(n,2)),c=count(root(n,3));
  let total=phi(n,a)+(b+a-2)*(b-a+1)/2;
  for(let i=a;i<b;i++){const w=Math.floor(n/pr[i]);total-=count(w);
   if(i<c){const lim=count(root(w,2));for(let j=i;j<lim;j++)total-=count(Math.floor(w/pr[j]))-j;}}
  if(!Number.isSafeInteger(total)||total<0)throw Error("invalid prime count");
  memo.set(n,total);return total;}
 return n=>n<2?0:count(n);
}
function exceptionalTargets(X,primeCount){
 const root=isqrt(X),pairs=offsetEvents(2n*root);
 const parity=[0n,0n],multiplicity=[0n,0n];
 for(const [u,k] of pairs){if(k>2)throw Error("classification");if(X<u)continue;
  const hi=isqrt(X-u),lo=(u+1n)/2n,lower=lo>3n?lo:3n;
  if(hi<lower)continue;
  const roots=BigInt(primeCount(Number(hi))-primeCount(Number(lower-1n)));
  const j=Number(u%2n);parity[j]+=roots;multiplicity[j]+=roots*BigInt(k-1);}
 return {X:String(X),max_prime_root:String(root),odd_primes_at_root_boundary:primeCount(Number(root))-Number(root>=2n),
    distinct_shifts:pairs.length,even_shift_targets:String(parity[0]),odd_shift_targets:String(parity[1]),
    distinct_target_integers:String(parity[0]+parity[1]),duplicate_index_labels:String(multiplicity[0]+multiplicity[1]),duplicate_even_shifts:String(multiplicity[0]),duplicate_odd_shifts:String(multiplicity[1])};
}
if(typeof module!=="undefined")module.exports={exceptionalTargets,primeCounts,offsetEvents,isqrt};
if(typeof require!=="undefined"&&require.main===module){const xx=process.argv.slice(2).map(BigInt),pi=primeCounts(Number(isqrt(xx.reduce((a,b)=>a>b?a:b))));console.log(JSON.stringify(xx.map(x=>exceptionalTargets(x,pi)),null,2));}
