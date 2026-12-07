// Exact BigInt triangular CRT construction and direct pair audit.
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const mod=(a,p)=>((a%p)+p)%p;
function power(a,b,p){let v=1;for(;b;b=Math.floor(b/2),a=a*a%p)if(b%2)v=v*a%p;return v;}
function root(p){let z=2;while(power(z,(p-1)/2,p)!==p-1)z++;const i=power(z,(p-1)/4,p);if(i*i%p!==p-1)throw Error("root");return i}
function primes(lo,hi){const t=new Uint8Array(hi);for(let p=2;p*p<hi;p++)if(!t[p])for(let k=p*p;k<hi;k+=p)t[k]=1;return Array.from({length:hi-lo},(_,k)=>lo+k).filter(p=>p>2&&p%4===1&&!t[p]);}
function crt(x,q,y,p){const P=BigInt(p),v=Number(mod(q,P)),z=Number(mod(y-x,P));if(!v)throw Error("noncoprime");return [x+q*BigInt(z*power(v,p-2,p)%p),q*P]}
function build(m,r,ranges,cap){
 const labs=[];for(let j=1;j<m;j++)for(let l=0;l<j;l++)for(let t=1-r;t<r;t++)if((j-l+t)&1)labs.push({j,l,t,ps:[]});
 const blocks=ranges.map(([lo,hi])=>{const p=primes(lo,hi);if(cap)p.splice(cap);if(p.length<=labs.length)throw Error("not enough primes");return p});
 const reserved=blocks.map(p=>p[0]);const c=reserved.reduce((a,p)=>a*BigInt(p),1n);
 for(const block of blocks)for(let k=1;k<block.length;k++)labs[(k-1)%labs.length].ps.push(block[k]);
 const h=[0n],seen=new Set();for(let t=1;t<r;t+=2)seen.add((c*BigInt(t))**2n);
 let tries=0;
 for(let j=1;j<m;j++){
  let x=0n,q=1n;if(j===1){q=c;}
  const labels=labs.filter(z=>z.j===j);
  for(const {l,t,ps} of labels)for(const p of ps)[x,q]=crt(x,q,h[l]-c*BigInt(t)+BigInt(root(p)*(j-l)),p);
  for(let k=0;;k++){
   tries++;const y=x+q*BigInt(k),d=labels.map(({l,t})=>BigInt((j-l)**2)+(y-h[l]+c*BigInt(t))**2n);
   if(new Set(d).size===d.length&&d.every(v=>!seen.has(v))){h.push(y);for(const v of d)seen.add(v);break}
  }
 }
 const A=[],B=[];for(let j=0;j<m;j++)for(let k=0;k<r;k++)((j+k)&1?B:A).push({x:j,y:h[j]+c*BigInt(k),k});
 const D=new Set();let checks=0;
 const map=new Map(labs.map(z=>[[z.j,z.l,z.t].join(","),z]));
 for(const a of A)for(const b of B){
  const d=BigInt((a.x-b.x)**2)+(a.y-b.y)**2n;D.add(d);
  const ps=a.x===b.x?reserved:map.get((a.x>b.x?[a.x,b.x,a.k-b.k]:[b.x,a.x,b.k-a.k]).join(",")).ps;
  for(let i=0;i<blocks.length;i++){
   // Each label received at least one prime in each block. Ranges are disjoint.
   const p=ps.find(p=>p>=ranges[i][0]&&p<ranges[i][1]);if(!p||d%BigInt(p)!==0n)throw Error("coverage");
   checks++;
  }
 }
 if(D.size!==seen.size||[...D].some(v=>!seen.has(v)))throw Error("actual palette mismatch");
 const g=[...D].reduce(gcd,0n);if(g!==1n)throw Error("nonprimitive");
 const M=blocks.flat().reduce((a,p)=>a*BigInt(p),1n),height=[BigInt(m-1),...h.map(v=>v+c*BigInt(r-1))].reduce((a,b)=>a>b?a:b);
 let ratio=0,scaled=height;while(scaled*10n<M){scaled*=10n;ratio++}
 const mass=blocks.flat().reduce((s,p)=>s+Math.log(p)/p,0);
 return {m,r,n:m*r/2,ranges,cap,primesPerBlock:blocks.map(b=>b.length),mass,actualPalette:D.size,expectedPalette:r/2+(m*m/4)*(r-1)+(m*(m-2)/4)*r,pairs:A.length*B.length,checks,tries,primitive:String(g),heightDigits:String(height).length,periodDigits:String(M).length,ratioStrictPower10:ratio,c:String(c),h:h.map(String)};
}
const results=[
 build(4,4,[[400,800],[1600,3200],[6400,12800]],null),
 build(6,6,[[2000,4000],[8000,16000],[32000,64000]],100),
 build(8,8,[[5000,10000],[20000,40000],[80000,160000]],220),
 build(4,8,[[800,1600],[3200,6400],[12800,25600],[51200,102400]],50)
];
console.log(JSON.stringify(results,null,2));
