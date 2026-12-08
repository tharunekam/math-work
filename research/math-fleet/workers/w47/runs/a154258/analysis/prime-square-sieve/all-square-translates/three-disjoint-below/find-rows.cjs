function findRows(lo, hi) {
 if (!Number.isInteger(lo) || !Number.isInteger(hi) || lo < 3200001 || hi < lo || hi > 3300000) throw Error("root range");
 const table=new Uint8Array(hi+2); table.fill(1,2);
 for(let p=2;p*p<table.length;p++) if(table[p]) for(let j=p*p;j<table.length;j+=p)table[j]=0;
 const primes=[];for(let p=2;p<table.length;p++)if(table[p])primes.push(p);
 const f=[0,1];while(f.at(-1)<=(hi+1)**2)f.push(f.at(-1)+f.at(-2));
 const shifts=[],base=new Map();
 for(let t=2; f[t]**2 <= (hi+1)**2; t++)for(let s=2; f[s]+f[t]**2<=(hi+1)**2;s++){
   if(!(f[s]%2||f[t]%2))continue;
   const u=f[s]+f[t]**2;shifts.push({u,s,t});
   if(u<=2*hi){if(!base.has(u))base.set(u,[]);base.get(u).push([s,t])}
 }
 shifts.sort((x,y)=>x.u-y.u||x.s-y.s||x.t-y.t);
 const menus=[0,1].map(k=>shifts.filter(x=>x.u%2===k));
 const offsets=[...base.keys()].sort((x,y)=>x-y);
 const tree=new Map(),rows=[];
 function power(g,e,n){let a=BigInt(g),b=BigInt(e),mod=BigInt(n),r=1n;for(;b;b/=2n,a=a*a%mod)if(b%2n)r=r*a%mod;return r}
 function factor(n){const ps=[];for(const p of primes){if(p*p>n)break;while(n%p===0){ps.push(p);n/=p}}if(n>1)ps.push(n);return ps}
 function certify(n){if(tree.has(n))return true;if(n<=10000){if(!table[n])return false;tree.set(n,[n,0,[]]);return true}const ps=factor(n-1),un=[...new Set(ps)];
  if(!un.every(certify)||ps.reduce((a,b)=>a*b,1)!==n-1)return false;
  for(let g=2;g<300;g++){if(power(g,n-1,n)!==1n)return false;if(un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}}
  for(let g=300;g<n;g++)if(power(g,n-1,n)===1n&&un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}return false}
 function screened(n){for(const p of primes){if(p>300)break;if(n%p===0)return false}const e=n-1;let d=e,s=0;while(d%2===0){d/=2;s++}let v=power(2,d,n),N=BigInt(n);if(v===1n||v===N-1n)return true;for(let j=1;j<s;j++){v=v*v%N;if(v===N-1n)return true}return false}

 function firstGreater(arr,h){let lo=0,hi=arr.length;while(lo<hi){let mid=(lo+hi)>>>1;if(arr[mid].u<=h)lo=mid+1;else hi=mid}return lo}
 function matching(candidates,at,keep){if(keep.length===3)return keep;
  for(let i=at;i<candidates.length;i++){const q=candidates[i];if(keep.every(a=>a.s!==q.s&&a.t!==q.t&&a.u!==q.u)){const got=matching(candidates,i+1,keep.concat([q]));if(got)return got}}return null}
 let count=0,maxRetreat=0;const gaps=[0,0,0,0];
 for(let m=lo;m<=hi;m++){if(!table[m])continue;const C=m*m,cache=new Map(),data=[];
  for(const h of offsets){if(h>2*m)break;const us=new Set(base.get(h).map(v=>v[0])),ut=new Set(base.get(h).map(v=>v[1])),menu=menus[h%2],cand=[];let answer=null;
   for(let j=firstGreater(menu,h);j<menu.length;j++){const q=menu[j],p=C+h-q.u;if(p<3)break;if(us.has(q.s)||ut.has(q.t))continue;
    if(!cache.has(p))cache.set(p,screened(p)&&certify(p));if(!cache.get(p))continue;
    cand.push(q);if(cand.length>=3){answer=matching(cand,0,[]);if(answer)break}
   }
   if(!answer)throw Error("no disjoint triple "+m+" "+h);
   const distances=answer.map(q=>q.u-h);gaps[distances.filter(d=>d<2*m-1).length]++;maxRetreat=Math.max(maxRetreat,...distances);
   data.push([h,...answer.map(q=>[q.s,q.t])]);count++;
  }rows.push([m,data])
 }
 return {low:lo,high:hi,root_count:rows.length,inputs:count,witnesses:3*count,preceding_gap_counts:gaps,max_retreat:maxRetreat,rows,certificates:[...tree.values()]};
}
module.exports={findRows};
if(require.main===module){const [lo,hi]=process.argv.slice(2).map(Number);console.log(JSON.stringify(findRows(lo,hi)))}
