function primes(n){const t=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!t[i]){p.push(i);for(let j=i*i;j<=n;j+=i)t[j]=1;}return p;}
function powTrace(x,j,p){let a=1,b=0,c=x,d=1;const D=(x*x+1)%p;for(;j;j=Math.floor(j/2)){if(j%2)[a,b]=[(a*c+b*d*D)%p,(a*d+b*c)%p];[c,d]=[(c*c+d*d*D)%p,2*c*d%p];}return [a,b];}
function census(x0,x1,pCap=2000){const Mseq=[2,4,8,24,120,360,2520,27720,360360],pp=primes(pCap),cache=new Map,certs=[],exceptions=[];
 if(pCap<=8000)Mseq.pop();
 function get(x,p){const k=p+','+x;if(cache.has(k))return cache.get(k);
  const fin=Mseq[Mseq.length-1],[u,v]=powTrace(x,fin,p);if(u!==1||v!==0){cache.set(k,null);return null;}
  const sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
  const h=[1,x];while(h.length<=fin+1){const n=h.length,y=(2*x*h[n-1]+h[n-2])%p;if(h[n-1]===1&&y===x)break;h.push(y);}
  const T=h.length-1;if(fin%T)throw Error('period control');const z={p,T,h,sq};cache.set(k,z);return z;
 }
 for(let X=x0;X<=x1;X++){const fo=pp.find(p=>p%24===11&&(2*(X%p)**2+1)%p===0);if(fo){certs.push([X,0,[fo]]);continue;}
  const filters=pp.map(p=>get(X%p,p)).filter(Boolean),used=[],done=new Set;let live=[[1,1]],last=2,ok=false;
  for(const M of Mseq){if(last!==M){const old=live;live=[];for(const [a,b]of old)for(let i=a;i<M;i+=last)for(let j=b;j<M;j+=last)live.push([i,j]);last=M;}
   for(const f of filters){const {p,T,h,sq}=f;if(M%T||done.has(p))continue;done.add(p);const z=[];for(const pair of live){if(sq[(1+h[pair[0]%T]*h[pair[1]%T])%p])z.push(pair);}if(z.length!==live.length)used.push(p);live=z;if(!live.length)break;}
   if(!live.length){certs.push([X,M,used]);ok=true;break;}
  }
  if(!ok)exceptions.push([X,live.length,live.slice(0,8)]);
  if(cache.size>100000)cache.clear();
 }return {x0,x1,pCap,periods:Mseq,certs,exceptions};}
const [first,last,cap]=process.argv.slice(2).map(Number);console.log(JSON.stringify(census(first,last,cap||2000)));
