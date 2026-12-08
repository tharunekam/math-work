function streamSHA(){
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),buf=new Uint8Array(64),w=new Uint32Array(64);
let pos=0,total=0;
const r=(x,k)=>(x>>>k)|(x<<(32-k));
function block(){
 for(let i=0;i<16;i++)w[i]=buf[4*i]<<24|buf[4*i+1]<<16|buf[4*i+2]<<8|buf[4*i+3];
 for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10))}
 let [a,b,c,d,e,f,g,z]=h;
 for(let i=0;i<64;i++){const t=(z+(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0, u=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
 z=g;g=f;f=e;e=(d+t)>>>0;d=c;c=b;b=a;a=(t+u)>>>0}
 h[0]+=a;h[1]+=b;h[2]+=c;h[3]+=d;h[4]+=e;h[5]+=f;h[6]+=g;h[7]+=z;pos=0;
}
function byte(c){buf[pos++]=c;if(pos===64)block()}
return {write(s){total+=s.length;for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>127)throw Error('expected ASCII');byte(c)}},finish(){const count=BigInt(total)*8n;byte(128);while(pos!==56)byte(0);for(let j=7;j>=0;j--)byte(Number((count>>BigInt(8*j))&255n));return Array.from(h,q=>q.toString(16).padStart(8,'0')).join('')}};
}

function smallPrimes(limit){
 const c=new Uint8Array(limit+1),pr=[];
 for(let p=2;p<=limit;p++)if(!c[p]){pr.push(p);if(p*p<=limit)for(let n=p*p;n<=limit;n+=p)c[n]=1;}
 return pr;
}
function givenOffsets(limit){
 const f=[0,1],u=new Map();while(f.at(-1)<=limit)f.push(f.at(-1)+f.at(-2));
 for(let i=2;f[i]<=limit;i++)for(let j=2;f[j]**2+f[i]<=limit;j++){
  if(!((f[i]%2)||(f[j]%2)))continue;
  const d=f[i]+f[j]**2;if(!u.has(d))u.set(d,[]);u.get(d).push([i,j]);
 }
 return {f,u};
}
function primeWindow(lo,hi,pr){
 if(!(lo>2&&hi<2**53))throw Error('window exceeds exact integer arithmetic');
 if(lo%2===0)lo++;
 const mark=new Uint8Array(1+Math.floor((hi-lo)/2));
 for(const p of pr){if(p===2)continue;if(p*p>hi)break;let first=Math.max(p*p,Math.ceil(lo/p)*p);if(first%2===0)first+=p;
  for(let j=(first-lo)/2;j<mark.length;j+=p)mark[j]=1;}
 return p=>p>=lo&&p<=hi&&p%2===1&&!mark[(p-lo)/2];
}
function chooseK(edges,k,start=0,used=new Set(),chosen=[]){
 if(chosen.length===k)return chosen.slice();
 for(let q=start;q<edges.length;q++){
  if(edges.length-q<k-chosen.length)break;
  const e=edges[q],[s,t]=e;if(used.has(s)||used.has(t)||s===t)continue;
  used.add(s);used.add(t);chosen.push(e);
  const found=chooseK(edges,k,q+1,used,chosen);
  if(found)return found;
  chosen.pop();used.delete(s);used.delete(t);
 }
 return null;
}
function solveRoots(lo,hi,width,k){
 const pr=smallPrimes(hi+4),rows=[],totals={},witnessHash=streamSHA();let total=0,minimum=k,rootCount=0;
 for(const m of pr){if(m<lo||m>hi)continue;rootCount++;
  const cap=width*m,base=m*m,h=givenOffsets(cap),source=[...h.u].filter(([d])=>d<=2*m).sort((a,b)=>a[0]-b[0]), alternatives=[...h.u].sort((a,b)=>a[0]-b[0]);
  const inWindow=primeWindow(base-cap,base+2*m,pr),verified=new Map(),full=givenOffsets(base+2*m-3),far=[...full.u].filter(([v])=>v>cap).sort((a,b)=>a[0]-b[0]);let farCount=0,farMax=0;
  function isPrime(p){
   if(p>=base-cap)return inWindow(p);
   if(p<3||p%2===0)return false;
   if(verified.has(p))return verified.get(p);
   let result=true;
   for(const q of pr){if(q*q>p)break;if(p%q===0){result=p===q;break}}
   verified.set(p,result);return result;
  }
  const hist={},weak=[];let low=k,least=null,digest=streamSHA();
  for(const [d,reps] of source){const orig=new Set(reps.flat()),target=base+d,edges=[];
   for(const [v,w] of alternatives){
    const p=target-v;if(p===base||!isPrime(p))continue;
    const pair=w.find(([s,t])=>s!==t&&!orig.has(s)&&!orig.has(t));
    if(pair)edges.push([pair[0],pair[1],p,v]);
   }
   let found=chooseK(edges,k);
   if(!found){farCount++;for(const [v,w] of far){
    const p=target-v;if(p<3)break;if(p%2!==1)continue;
    const pair=w.find(([s,t])=>s!==t&&!orig.has(s)&&!orig.has(t));if(!pair||!isPrime(p))continue;
    edges.push([pair[0],pair[1],p,v]);found=chooseK(edges,k);
    if(found){farMax=Math.max(farMax,v);break}
   }}
   if(!found)for(let l=k-1;l>=0;l--){found=chooseK(edges,l);if(found)break;}
   const n=found.length;if(n<k)weak.push([d,n]);
   if(n<low||least===null){low=n;least=[d,found]}
   const taken=new Set(),seen=new Set();
   for(const [s,t,p,v] of found){if(p+full.f[s]+full.f[t]**2!==target||s<2||t<2||s===t||orig.has(s)||orig.has(t)||taken.has(s)||taken.has(t)||seen.has(p)||v!==full.f[s]+full.f[t]**2||!isPrime(p)||(!(full.f[s]%2)&&!(full.f[t]%2)))throw Error('invalid matched witness');
    taken.add(s);taken.add(t);seen.add(p);}
   const line=JSON.stringify([m,d,reps,found])+'\n';digest.write(line);witnessHash.write(line);
   hist[n]=(hist[n]||0)+1;totals[n]=(totals[n]||0)+1;total++;
  }
  minimum=Math.min(minimum,low);rows.push({root:m,distinct_inputs:source.length,minimum_truncated_matching:low,histogram:hist,large_offset_fallback_targets:farCount,largest_fallback_offset:farMax,worst_example:least,undersized:weak,sha256:digest.finish()});
 }
 return {root_interval:[lo,hi],alternative_cutoff_in_root_units:width,requested_matching:k,prime_roots:rootCount,distinct_targets:total,global_minimum_truncated_matching:minimum,histogram:totals,witnesses_sha256:witnessHash.finish(),rows,exit:0};
}

if(typeof module!=="undefined")module.exports={solveRoots};
if(typeof require!=="undefined"&&require.main===module){const [lo,hi,width,k]=process.argv.slice(2).map(Number);console.log(JSON.stringify(solveRoots(lo,hi,width,k)))}
