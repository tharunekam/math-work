function squarePacking(lo,hi){
 if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<3200001||hi<lo||hi>10000000||hi-lo>100000)throw Error("bounded integral prime-root range");
 const table=new Uint8Array(hi+2);table.fill(1,2);for(let p=2;p*p<table.length;p++)if(table[p])for(let j=p*p;j<table.length;j+=p)table[j]=0;
 const primes=[];for(let p=2;p<table.length;p++)if(table[p])primes.push(p);
 const f=[0,1];while(f.at(-1)<=2*hi+27)f.push(f.at(-1)+f.at(-2));
 const hs=[2,3,11,27],rows=hs.map(h=>{let o=[];for(let t=2;f[t]**2<2*hi+h;t++)for(let s=2;f[s]+f[t]**2<2*hi+h;s++){
  const v=f[s]+f[t]**2-h;if(v>0&&v%2===0&&(f[s]%2||f[t]%2))o.push({s,t,v})}return o.sort((a,b)=>a.v-b.v||a.s-b.s||a.t-b.t)});
 const tree=new Map(),W=[];
 function power(g,e,n){let a=BigInt(g),b=BigInt(e),mod=BigInt(n),r=1n;for(;b;b/=2n,a=a*a%mod)if(b%2n)r=r*a%mod;return r}
 function factor(n){const ps=[];for(const p of primes){if(p*p>n)break;while(n%p===0){ps.push(p);n/=p}}if(n>1)ps.push(n);return ps}
 function certify(n){if(tree.has(n))return true;if(n<=10000){if(!table[n])return false;tree.set(n,[n,0,[]]);return true}const ps=factor(n-1),un=[...new Set(ps)];
  if(!un.every(certify)||ps.reduce((a,b)=>a*b,1)!==n-1)return false;
  for(let g=2;g<300;g++){if(power(g,n-1,n)!==1n)return false;if(un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}}
  for(let g=300;g<n;g++)if(power(g,n-1,n)===1n&&un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}return false}
 function screened(n){for(const p of primes){if(p>300)break;if(n%p===0)return false}const e=n-1;let d=e,s=0;while(d%2===0){d/=2;s++}let v=power(2,d,n),N=BigInt(n);if(v===1n||v===N-1n)return true;for(let j=1;j<s;j++){v=v*v%N;if(v===N-1n)return true}return false}
 let maxSpan=0,largestIndex=0,roots=0;for(let m=lo;m<=hi;m++){if(!table[m])continue;roots++;const sq=m*m,cache=new Map(),poss=hs.map(()=>[]),next=[0,0,0,0];
 function fill(k,n){const arr=rows[k];while(poss[k].length<n&&next[k]<arr.length){const q=arr[next[k]++];if(q.v>=2*m-1){next[k]=arr.length;break}
   if(!cache.has(q.v))cache.set(q.v,screened(sq-q.v));if(cache.get(q.v))poss[k].push(q)}}
 function choose(k,picked,sUsed,tUsed,vUsed,last){if(k===8)return picked;
   const h=k%4;for(let j=last[h]+1;j<poss[h].length;j++){const q=poss[h][j];if(sUsed.has(q.s)||tUsed.has(q.t)||vUsed.has(q.v))continue;
     sUsed.add(q.s);tUsed.add(q.t);vUsed.add(q.v);const prior=last[h];last[h]=j;
     const result=choose(k+1,picked.concat([[hs[h],q.s,q.t,sq-q.v]]),sUsed,tUsed,vUsed,last);
     if(result)return result;last[h]=prior;sUsed.delete(q.s);tUsed.delete(q.t);vUsed.delete(q.v)}return null}
 let chosen;for(const quota of [5,9,16,32,100000]){
   for(let k=0;k<4;k++)fill(k,quota);chosen=choose(0,[],new Set,new Set,new Set,[-1,-1,-1,-1]);if(chosen)break
 }if(!chosen)throw Error("no eight-way adjacent packing at prime square "+m);
 if(!chosen.every(row=>certify(row[3])))throw Error("primality certificate failed at "+m);
 W.push([m,chosen]);maxSpan=Math.max(maxSpan,...chosen.map(row=>sq-row[3]));largestIndex=Math.max(largestIndex,...chosen.flatMap(row=>[row[1],row[2]]))}
 return{low:lo,high:hi,root_count:roots,inputs:4*roots,witnesses:8*roots,largest_negative_displacement:maxSpan,largest_index:largestIndex,rows:W,certificates:[...tree.values()]}
}
module.exports={squarePacking};
if(require.main===module){const [a,b]=process.argv.slice(2).map(Number);console.log(JSON.stringify(squarePacking(a,b)));}
