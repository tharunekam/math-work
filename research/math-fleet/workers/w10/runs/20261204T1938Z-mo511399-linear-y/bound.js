
function abs(n){return n<0n?-n:n;}
function boundV(E,V){
 const hnum=4n*E[1]*V**3n+4n*E[4]*V*V-E[5]*E[5],knum=4n*V*V+2n*V*E[3]+E[1]*E[5];
 if(hnum===0n)return {bound:0n,type:"H0"};
 const jnum=4n*V**3n*knum-E[5]*hnum;
 if(jnum===0n){const anum=-2n*V*knum;if(anum%hnum)return{bound:0n,type:"J0-nonintegral"};const A=anum/hnum;return{bound:A>=6n?(A-3n)/3n:0n,type:"J0"};}
 const j=abs(jnum),l=6n*abs(V)*abs(hnum),r=4n*V*V*abs(knum);
 const good=a=>j*a*a*a<=l*a+r;
 let lo=0n,hi=1n;while(good(hi))hi*=2n;
 while(hi-lo>1n){const mid=(lo+hi)>>1n;if(good(mid))lo=mid;else hi=mid;}
 return {bound:lo,type:"generic"};
}
function enumerate(N,visit){
 const primes=[];for(let p=2;p<=N;p++)if(!primes.some(q=>q*q<=p&&p%q===0))primes.push(p);
 const index=new Map(primes.map((p,i)=>[p,i]));
 const mask=n=>{let m=0n;for(const p of primes){if(p*p>n)break;let o=false;while(n%p===0){n/=p;o=!o;}if(o)m^=1n<<BigInt(index.get(p));}if(n>1)m^=1n<<BigInt(index.get(n));return m;};
 const m=Array.from({length:N+1},(_,i)=>i?mask(i):0n),groups=new Map();
 for(let i=1;i<=N-2;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<=N;k++){const key=(m[i]^m[j]^m[k]).toString();if(!groups.has(key))groups.set(key,[]);groups.get(key).push([i,j,k]);}
 for(const g of groups.values())for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){if(g[i][2]<g[j][0])visit(g[i].concat(g[j]));}
}
return{boundV,enumerate};