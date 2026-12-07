function assert(x,s){if(!x)throw Error(s)}

function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}

function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}

function powmod(a,e,p){let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e=Math.floor(e/2)}return x}

function root(p){let a=2;while(powmod(a,(p-1)/2,p)!==p-1)a++;let x=powmod(a,(p-1)/4,p);assert(x*x%p===p-1,"root");return BigInt(Math.min(x,p-x))}

function mod(a,m){let b=a%m;return b<0n?b+m:b}

function inverse(a,p){let r=p,s=mod(a,p),u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}assert(r===1n,"coprime");return mod(u,p)}

function crt(z,M,a,p){return [z+M*mod((a-z)*inverse(M,p),p),M*p]}

function replicate(P,r,starts,extra){
  let U=4*r+1;while(U%6!==5)U++;let V=U+2,q=U*V,a=(3*V*V-U*U)/2,b=(3*V*V+U*U)/2,h=[0,b,a],phase=[0,1,1],X=Array.from({length:P},(_,j)=>10*2**j);
  assert(gcd(BigInt(a),BigInt(q))===1n&&gcd(BigInt(b),BigInt(q))===1n&&b*b-a*a===3*q*q&&q>4*(2*r-2)**2,"template");
  let labels=[];
  for(let j=1;j<P;j++)for(let l=0;l<j;l++){
    let set=new Map();
    for(let i=0;i<3;i++)for(let u=0;u<3;u++)for(let k=0;k<r;k++)for(let t=0;t<r;t++)if((k+phase[i]-t-phase[u])%2!==0){
      let z=[j,l,X[j]-X[l]+i-u,h[i]-h[u]+q*(k-t)];set.set(z.join(","),z);
    }
    labels.push(...[...set.values()].sort((a,b)=>a[2]-b[2]||a[3]-b[3]));
  }
  assert(labels.length===P*(P-1)/2*(7*r-4),"labels");
  let alloc=labels.map(()=>[]),reserved=[],blocks=[],M=1n,C=1n,mass=0;
  for(let start of starts){
    let ps=[];for(let p=start;p<2*start&&ps.length<labels.length+1+extra;p++)if(p%4===1&&q%p&&prime(p))ps.push(p);
    assert(ps.length>=labels.length+1,"primes");blocks.push(ps);C*=BigInt(ps[0]);reserved.push(ps[0]);
    ps.forEach((p,i)=>{M*=BigInt(p);mass+=Math.log(p)/p;if(i)alloc[(i-1)%labels.length].push(p)});
  }
  let qC=BigInt(q)*C,H=[0n],lifts=[],palette=new Set();
  for(let i=0;i<3;i++)for(let u=0;u<3;u++)for(let k=0;k<r;k++)for(let t=0;t<r;t++)if((k+phase[i]-t-phase[u])%2!==0)palette.add((qC*BigInt(i-u))**2n+(C*BigInt(h[i]-h[u]+q*(k-t)))**2n);
  assert(palette.size===7*r/2-3,"internal");
  for(let j=1;j<P;j++){
    let z=j===1?1n:0n,m=j===1?C:1n,active=labels.map((v,i)=>[v,i]).filter(([v])=>v[0]===j);
    for(let [[_,l,dx,dy],i] of active)for(let p of alloc[i]){let pp=BigInt(p);[z,m]=crt(z,m,H[l]-C*BigInt(dy)+root(p)*qC*BigInt(dx),pp)}
    let hj,values,lift=0,limit=(labels.length+palette.size+1)**2;
    for(;lift<=limit;lift++){
      hj=z+BigInt(lift)*m;values=new Set(active.map(([[_,l,dx,dy]])=>(qC*BigInt(dx))**2n+(hj-H[l]+C*BigInt(dy))**2n));
      if(values.size===active.length&&[...values].every(v=>!palette.has(v)))break;
    }
    assert(lift<=limit,"lift");H.push(hj);lifts.push(lift);for(let v of values)palette.add(v);
  }
  let A=[],B=[],height=0n,seen=new Set();
  for(let j=0;j<P;j++)for(let i=0;i<3;i++)for(let k=0;k<r;k++){
    let x=qC*BigInt(X[j]+i),y=H[j]+C*BigInt(h[i])+qC*BigInt(k),key=x+","+y;assert(!seen.has(key),"distinct");seen.add(key);((k+phase[i])%2?B:A).push([x,y]);for(let z of [x,y])if((z<0n?-z:z)>height)height=z<0n?-z:z;
  }
  let n=3*P*r/2;assert(A.length===n&&B.length===n,"balance");
  let actual=new Set(),checks=0;
  for(let [x,y] of A)for(let [u,v] of B){let d=(x-u)**2n+(y-v)**2n;actual.add(d);for(let ps of blocks){assert(ps.some(p=>d%BigInt(p)===0n),"coverage");checks++}}
  assert(actual.size===7*r/2-3+P*(P-1)/2*(7*r-4)&&actual.size===palette.size&&[...actual].every(d=>palette.has(d)),"palette");
  assert([...actual].reduce((a,b)=>gcd(a,b),0n)===1n,"primitive");
  let allocatedChecks=0;
  labels.forEach(([j,l,dx,dy],i)=>{let d=(qC*BigInt(dx))**2n+(H[j]-H[l]+C*BigInt(dy))**2n;for(let p of alloc[i]){assert(d%BigInt(p)===0n,"allocated");allocatedChecks++}});
  let ratio=Math.max(0,M.toString().length-height.toString().length-1);while(height*10n**BigInt(ratio+1)<M)ratio++;while(height*10n**BigInt(ratio)>=M)ratio--;
  let fingerprints=[[1,1000000007],[2,1000000009],[3,998244353]].map(([k,p])=>Number([...actual].reduce((s,d)=>(s+(d%BigInt(p))**BigInt(k))%BigInt(p),0n)));
  return {P,r,starts,extra,n,U,V,q,internal:7*r/2-3,K:actual.size,mixed_pairs:n*n,pair_block_checks:checks,allocated_checks:allocatedChecks,block_prime_counts:blocks.map(x=>x.length),weighted_mass:mass,ratio_power:ratio,physical_digits:height.toString().length,period_digits:M.toString().length,lifts,fingerprints,primitive:true};
}
const scopes=[[3,4,[2000,8000,32000],20],[3,6,[3000,12000,48000],30],[4,4,[4000,16000,64000],40],[4,6,[5000,20000,80000],25],[4,8,[8000,32000,128000],50]];
console.log(JSON.stringify(scopes.map(x=>replicate(...x)),null,2));
