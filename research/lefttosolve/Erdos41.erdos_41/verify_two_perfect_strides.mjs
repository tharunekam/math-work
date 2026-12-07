// Run with Node.js. Physical sites, moduli, and all triple sums use BigInt.
function test(p,k){
  const norm=x=>(x%p+p)%p, pow=(x,j)=>{let a=1;while(j){if(j&1)a=norm(a*x);x=norm(x*x);j=Math.floor(j/2);}return a;};
  function demand(ok,msg){if(!ok)throw Error(p+'/'+k+': '+msg);}
  let g=2;while(new Set(Array.from({length:p-1},(_,j)=>pow(g,j))).size<p-1)g++;
  const log=new Map(Array.from({length:p-1},(_,j)=>[pow(g,j),j])), c=pow(g,(p-1)/k), inv=t=>pow(t,p-2);
  const subgroup=new Set(Array.from({length:k},(_,j)=>pow(c,j)));
  const sig=(j,neg)=>((k-j)%k)*2+1-neg, tau=(j,neg)=>((k+1-j)%k)*2+1-neg;
  const tag=(fn,j,neg)=>Math.min(2*j+neg,fn(j,neg));
  const tags=fn=>new Map([...new Set(Array.from({length:2*k},(_,s)=>tag(fn,Math.floor(s/2),s%2)))].sort((a,b)=>a-b).map((s,i)=>[s,4n**BigInt(i)]));
  const C=tags(sig), D=tags(tau), seen=new Set(), sites=[];
  const guard=new Set([...subgroup,...[...subgroup].map(t=>norm(-t))]);
  for(let u=1;u<p;u++) {if(seen.has(u)||guard.has(norm(u*u)))continue;
    for(let j=0;j<k;j++) for(let neg=0;neg<2;neg++){
      const t=norm(pow(c,j)*(neg?inv(u):u));demand(!seen.has(t),'orbit overlap');seen.add(t);if(k%2===1)seen.add(norm(-t));
      sites.push({u,t,j,neg,x:BigInt(norm(t+inv(t)))+3n*BigInt(p)*C.get(tag(sig,j,neg)),
        y:BigInt(norm(t+c*inv(t)))+3n*BigInt(p)*D.get(tag(tau,j,neg)),z:BigInt(log.get(u))});
    }
  }
  const mx=sites.reduce((m,s)=>s.x>m?s.x:m,0n),my=sites.reduce((m,s)=>s.y>m?s.y:m,0n);
  const B=10n*(mx+my+BigInt(p)+1n)+2n,M=B*B+B,N=B*B+1n;
  const gcd=(a,b)=>b?gcd(b,a%b):a;demand(gcd(M,N)===1n,'strides not coprime');
  for(const s of sites)s.a=M*s.x+N*s.y+s.z;
  const physical=new Set(sites.map(s=>s.a));demand(physical.size===sites.length,'duplicate site');
  for(const [m,fn] of [[M,t=>norm(c*inv(t))],[N,inv]]){
    const bins=new Map();for(const s of sites){const r=s.a%m;if(!bins.has(r))bins.set(r,[]);bins.get(r).push(s.t);}
    for(const bin of bins.values())demand(bin.length===2&&fn(bin[0])===bin[1],'wrong quotient fiber');
  }
  const sums=new Set();for(let i=0;i<sites.length;i++)for(let j=i;j<sites.length;j++)for(let l=j;l<sites.length;l++){
    const sum=sites[i].a+sites[j].a+sites[l].a;demand(!sums.has(sum),'triple collision');sums.add(sum);
  }
  return {p,k,n:sites.length,cycles:sites.length/(2*k),M1:String(M),M2:String(N),tripleSums:sums.size};
}
const cases=[[13,4],[17,4],[29,4],[41,4],[73,4],[97,4],[19,6],[37,6],[61,6],[41,8],[73,8],[101,10],[97,12],[41,5],[61,5],[71,7],[109,9]];
const result=cases.map(([p,k])=>test(p,k));
console.log(JSON.stringify(result));
