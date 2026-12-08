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

function allEquations(root,palette){
 const m=BigInt(root),square=m*m,limit=square+2n*m-3n;
 const f=[0n,1n];while(f[f.length-1]<=limit)f.push(f[f.length-1]+f[f.length-2]);
 const v=f.map(x=>x*x),lo=x=>Number(BigInt.asUintN(32,x)),hi=x=>Number(BigInt.asUintN(32,x>>32n));
 const l=f.map(lo),h=f.map(hi),sl=v.map(lo),sh=v.map(hi),N=4294967296;
 function enumerate(cap,fn){
   let count=0;for(let i=2;i<f.length&&f[i]+1n<=cap;i++){
     let jmax=2;while(jmax<v.length&&f[i]+v[jmax]<=cap)jmax++;
     for(let j=2;j<jmax;j++){if(!(l[i]&1)&&!(l[j]&1))continue;
       const x=l[i]+sl[j],y=(h[i]+sh[j]+Number(x>=N))>>>0;
       fn(i,j,x>>>0,y,count++);}
   }return count;
 }
 const bits=19,buckets=1<<bits,kshift=32-bits,starts=new Uint32Array(buckets+1);
 const nb=enumerate(limit,(s,t,x,y)=>{starts[(y>>>kshift)+1]++});
 for(let i=1;i<=buckets;i++)starts[i]+=starts[i-1];
 const next=starts.slice(),lx=new Uint32Array(nb),hx=new Uint32Array(nb),names=new Uint32Array(nb);
 if(f.length>=4096)throw Error('packed index width');
 enumerate(limit,(s,t,x,y)=>{const k=next[y>>>kshift]++;lx[k]=x;hx[k]=y;names[k]=s*4096+t});
 const count=902973,srcLow=new Uint32Array(count),srcHigh=new Uint32Array(count),srcName=new Uint32Array(count);
 if(enumerate(2n*m,(i,j,x,y,k)=>{srcLow[k]=x;srcHigh[k]=y;srcName[k]=4096*i+j})!==count)throw Error('input count');
 let ix=Uint32Array.from({length:count},(_,i)=>i),tmp=new Uint32Array(count);
 for(const [column,shift] of [[srcLow,0],[srcLow,16],[srcHigh,0],[srcHigh,16]]){
   const hist=new Uint32Array(65536);for(let k=0;k<count;k++)hist[(column[ix[k]]>>>shift)&65535]++;
   let sum=0;for(let j=0;j<hist.length;j++){const t=hist[j];hist[j]=sum;sum+=t}
   for(let k=0;k<count;k++){const row=ix[k];tmp[hist[(column[row]>>>shift)&65535]++]=row}
   [ix,tmp]=[tmp,ix];
 }
 const primes=palette.map(BigInt),deltas=primes.map(n=>square-n),dl=Uint32Array.from(deltas,lo),dh=Uint32Array.from(deltas,hi);
 for(let k=0;k<primes.length;k++)if(primes[k]<=2n||primes[k]===square||primes[k]%2n===0n||k>0&&primes[k]<=primes[k-1])throw Error('palette order');
 const sha=streamSHA(),pairHash=streamSHA(),primeHash=streamSHA();for(const n of primes)primeHash.write(n.toString()+'\n');
 let idx=0,positive=0,covered=0,exact_hits=0,checks=0;
 const histogram={};let lastx=-1,lasty=-1,seen=[];
 for(const row of ix){
   const x=srcLow[row],y=srcHigh[row],ij=srcName[row],i=ij>>>12,j=ij&4095;
   const u=f[i]+v[j];
   if(x!==lastx||y!==lasty){seen=[];lastx=x;lasty=y}
   if(seen.includes(u))continue;seen.push(u);
   pairHash.write(i+' '+j+'\n');let matches=0;
   for(let k=0;k<primes.length;k++){
     const low=x+dl[k],xx=low>>>0,yy=(y+dh[k]+Number(low>=N))>>>0,bin=yy>>>kshift;
     let best=4294967295;
     for(let n=starts[bin];n<starts[bin+1];n++){
       if(lx[n]!==xx||hx[n]!==yy)continue;
       checks++;const key=names[n],s=key>>>12,t=key&4095;
       if(f[s]+v[t]===u+deltas[k]){exact_hits++;if(key<best)best=key}
     }
     if(best!==4294967295){const s=best>>>12,t=best&4095;if(primes[k]+f[s]+v[t]!==square+u)throw Error('wrong equation');
       sha.write(idx+' '+i+' '+j+' '+k+' '+s+' '+t+'\n');matches++}
   }
   histogram[matches]=(histogram[matches]||0)+1;if(matches)covered++;positive+=matches;idx++;
 }
 if(idx!==902023||nb!==3604773||pairHash.finish()!=='ca96dbfe5ae30b3e0dd46e2607cee71c6c3a0bc8609c35d187c7f12dd584f25e')throw Error('canonical input order');
 return {root:String(m),prime_count:primes.length,queries:primes.length*idx,eligible_pairs:count,
  distinct_originals:idx,complete_alternative_pairs:nb,full_integer_checks:checks,all_matching_index_pairs:exact_hits,
  distinct_originals_covered:covered,positive_distinct_prime_offset_pairs:positive,histogram,
  palette_sha256:primeHash.finish(),matches_tsv_sha256:sha.finish(),exit:0};
}

if (typeof module!=='undefined') module.exports={allEquations};
