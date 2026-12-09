function allMixedRadicals(cap,end=192){
 const Fs=[0n,1n];for(let i=2;i<=2*end;i++)Fs.push(Fs[i-1]+Fs[i-2]);
 const ds=[];for(let t=6;t<=end;t++){ds.push(Fs[t]**2n+Fs[2*t-1]);if(t%3===1)ds.push(Fs[t]**2n+Fs[2*t-3]);}
 const first=[3,5,7,11,13,17,19,23,29,31,37,41,43];
 const maxP=Math.floor(cap/first.slice(0,9).reduce((a,b)=>a*b,1));
 const ps=[],sieve=new Uint8Array(maxP+1);for(let p=2;p<=maxP;p++)if(!sieve[p]){if(p>2)ps.push(p);for(let j=p*p;j<=maxP;j+=p)sieve[j]=1}
 const N=ds.length,W=Math.ceil(N/32),opts=[],residues=new Map();
 for(let p of ps){const by=new Map(),rp=new Uint16Array(N);residues.set(p,rp);for(let i=0;i<N;i++){const r=Number(ds[i]%BigInt(p));rp[i]=r;let a=by.get(r);if(!a){a=[];by.set(r,a)}a.push(i)}for(let [r,a] of by)if(a.length>=3){let bins=new Int32Array(W);for(let j of a)bins[j>>>5]|=1<<(j%32);opts.push({p,r,w:bins})}}
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
 const out=[];for(let count of [10,11]){
  if(first.slice(0,count).reduce((a,b)=>a*b,1)>cap)continue;
  let labels=new Map(),nodes=0,cuts=0,finalNodes=0,completions=0;const used=[],usedSet=new Set();
  function pad(prod,left,start){
   if(!left){completions++;labels.set(prod,1);return}
   for(let j=start;j<ps.length;j++){let p=ps[j];if(usedSet.has(p))continue;let bound=prod;for(let i=j;i<j+left;i++){if(i>=ps.length){bound=Infinity;break}bound*=ps[i]}if(bound>cap)break;pad(prod*p,left-1,j+1)}
  }
  function finish(holes,k,prod){
   finalNodes++;if(!holes.length){pad(prod,k,0);return}if(!k)return;
   let lower=1,i=0;for(let p of ps)if(!usedSet.has(p)){if(i++>=k-1)break;lower*=p}
   let max=Math.floor(cap/(prod*lower)),pivot=holes[0];for(let p of ps){if(p>max)break;if(usedSet.has(p))continue;let rp=residues.get(p),r=rp[pivot],next=holes.filter(j=>rp[j]!==r);if(k===1&&next.length)continue;
    usedSet.add(p);finish(next,k-1,prod*p);usedSet.delete(p)}
  }
  function rec(u,n,k,options,prod){
   nodes++;let low=1,idx=0;for(let p of ps)if(!usedSet.has(p)){if(idx++>=k-1)break;low*=p}
   const pmax=Math.floor(cap/(prod*low));
   
   if(n<=2*k){const holes=[];for(let i=0;i<N;i++)if(u[i>>>5]&(1<<(i%32)))holes.push(i);finish(holes,k,prod);return}if(!k){cuts++;return}
   let live=[];for(let o of options)if(o.p<=pmax){let c=0;for(let j=0;j<W;j++)c+=pop(u[j]&o.w[j]);if(c>=3)live.push([o,c])}
   live.sort((a,b)=>b[1]-a[1]);let cp=0,se=new Set();for(let [o,c] of live)if(!se.has(o.p)){se.add(o.p);cp+=c;if(se.size===k)break}cp+=2*(k-se.size);
   if(cp<n){cuts++;return}
   for(let i=0;i<live.length;i++){let [o,c]=live[i];if(c*k<n)break;let later=[];for(let j=i+1;j<live.length;j++)if(live[j][0].p!==o.p)later.push(live[j][0]);used.push(o.p);usedSet.add(o.p);rec(u.map((x,j)=>x&~o.w[j]),n-c,k-1,later,prod*o.p);usedSet.delete(o.p);used.pop()}
  }
  let u=new Int32Array(W);u.fill(-1);if(N%32)u[W-1]=2**(N%32)-1;rec(u,N,count,opts,1);out.push({count,nodes,cuts,finalNodes,completions,radicals:[...labels.keys()].sort((a,b)=>a-b)});
 }
 return {cap,end,sample:N,primes:ps.length,options:opts.length,branches:out}
}

function fixedMixedCovers(modulus,ps,end=480,all=true){
 const F=[0n,1n];for(let t=2;t<=2*end;t++)F.push(F[t-1]+F[t-2]);
 const ds=[];for(let t=6;t<=end;t++){ds.push(F[t]**2n+F[2*t-1]);if(t%3===1)ds.push(F[t]**2n+F[2*t-3])}
 const N=ds.length,W=Math.ceil(N/32),opts=[];for(let p of ps){let by=new Map();for(let i=0;i<N;i++){let r=Number(ds[i]%BigInt(p)),o=by.get(r);if(!o){o={r,w:new Int32Array(W),n:0};by.set(r,o)}o.w[i>>>5]|=1<<(i%32);o.n++}opts.push([...by.values()].sort((a,b)=>b.n-a.n))}
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
 function hit(u,o){let x=0;for(let i=0;i<W;i++)x+=pop(u[i]&o.w[i]);return x}
 let nodes=0,rows=[],choices=[];function solve(u,n,avail){nodes++;if(!n){rows.push([...choices].sort((a,b)=>a[0]-b[0]));return true}if(!avail.length)return false;
 const caps=[];let sum=0;for(let j of avail){let mx=0;for(let o of opts[j]){if(o.n<=mx)break;mx=Math.max(mx,hit(u,o))}caps[j]=mx;sum+=mx}if(sum<n)return false;
 let best=-1,ls=null;for(let j of avail){let need=n-sum+caps[j],sel=[];if(need<=0)sel.push(null);
 for(let o of opts[j]){if(o.n<Math.max(1,need))break;let score=hit(u,o);if(score>=Math.max(1,need))sel.push([o,score]);if(ls&&sel.length>=ls.length)break}
 if(!sel.length)return false;if(!ls||sel.length<ls.length){ls=sel;best=j;if(ls.length===1)break}}
 let rest=avail.filter(j=>j!==best),yes=false;for(let pair of ls){if(!pair){yes=solve(u,n,rest)||yes;}else{const [o,c]=pair;choices.push([ps[best],o.r]);yes=solve(u.map((x,j)=>x&~o.w[j]),n-c,rest)||yes;choices.pop()}if(yes&&!all)return true}return yes}
 const u=new Int32Array(W);u.fill(-1);if(N%32)u[W-1]=2**(N%32)-1;solve(u,N,ps.map((_,j)=>j));return {modulus,ps,end,sample:N,nodes,rows}
}
function factors(n) {
  const qs=[];
  for(let p=3;p*p<=n;p+=2)if(n%p===0){n/=p;qs.push(p)}
  if(n>1)qs.push(n);
  return qs;
}
const shortlist=allMixedRadicals(23329213966905,192);
const final=shortlist.branches.flatMap(x=>x.radicals).sort((a,b)=>a-b).map(m=>fixedMixedCovers(m,factors(m),480,true));
const survivors=final.filter(x=>x.rows.length);
if(final.length!==69 || survivors.length!==1 || survivors[0].modulus!==23329213966905 || survivors[0].rows.length!==1)throw Error("tail-only minimum");
console.log(JSON.stringify({shortlist,final},null,2));
