"use strict";

function isPrime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2;}
function run() {
  const connectivity=[],partialMaps=[];
  for(const p of [2,3,5,7,11,13,17]){
    let denseDomains=0,connectedInc=0,smallest=Infinity;
    for(let mask=1;mask<2**p;mask+=2){
      const inside=x=>!!(mask&(1<<x));
      const D=Array.from({length:p},(_,i)=>i).filter(inside);
      if(3*D.length<=2*p+1)continue;
      if(D.some(x=>!inside((p-x)%p)))continue;
      denseDomains++;
      for(let h=0;h<p;h++){
        const V=D.filter(t=>inside((t+h)%p)),seen=new Set([V[0]]),queue=[V[0]];
        for(let i=0;i<queue.length;i++)for(const w of V){
          if(!seen.has(w)&&inside((w-queue[i]+p)%p)){seen.add(w);queue.push(w);}
        }
        if(seen.size!==V.length)throw Error("Origin graph disconnected");
        smallest=Math.min(smallest,V.length);connectedInc++;
      }
    }
    connectivity.push({p,domains:denseDomains,increments:connectedInc,min_origins:smallest});
  }
  for(const p of [2,3,5,7]){
    let domains=0,maps=0,additive=0;
    for(let mask=1;mask<2**p;mask+=2){
      const S=Array.from({length:p},(_,x)=>x).filter(x=>mask>>x&1);
      if(3*S.length<=2*p+1||S.some(x=>!(mask>>((p-x)%p)&1)))continue;
      const relations=[];for(const x of S)for(const y of S)if(mask>>((x+y)%p)&1)relations.push([x,y,(x+y)%p]);
      domains++;
      for(let code=0;code<p**(S.length-1);code++){
        let tmp=code;const f=new Uint8Array(p);
        for(const x of S.slice(1)){f[x]=tmp%p;tmp=Math.floor(tmp/p);}
        maps++;
        if(!relations.every(([x,y,z])=>(f[x]+f[y])%p===f[z]))continue;
        additive++;
        if(!Array.from({length:p},(_,a)=>a).some(a=>S.every(x=>a*x%p===f[x])))throw Error("Extension missing");
      }
    }
    partialMaps.push({p,domains,maps,additive});
  }
  const linearSystems=[];
  for(const p of [11,13,17,19]){
    let domains=0,equations=0,solutions=0n,nativePartial=0;
    for(let mask=1;mask<2**p;mask+=2){
      const D=Array.from({length:p},(_,i)=>i).filter(i=>mask>>i&1);
      if(3*D.length<=2*p+1 || D.some(x=>!(mask>>((p-x)%p)&1)))continue;
      const cols=D.slice(1),rank=new Map();
      for(const x of D)for(const y of D) {
        const z=(x+y)%p;if(!(mask>>z&1))continue;
        const row=cols.map(c=>((x===c?1:0)+(y===c?1:0)-(z===c?1:0)+p)%p);equations++;
        for(let i=0;i<row.length;i++){
          if(!row[i])continue;
          if(!rank.has(i)){
            let inv=1;while(inv*row[i]%p!==1)inv++;
            rank.set(i,row.map(v=>v*inv%p));break;
          }
          const k=row[i],pivot=rank.get(i);for(let j=i;j<row.length;j++)row[j]=(row[j]-k*pivot[j]+p*p)%p;
        }
      }
      if(rank.size!==cols.length-1)throw Error("Unexpected non-scalar partial solution");
      domains++;if(D.length<p)nativePartial++;
      solutions+=BigInt(p)**BigInt(cols.length-rank.size);
    }
    linearSystems.push({p,domains,genuinely_partial_domains:nativePartial,equations,total_solutions:solutions.toString()});
  }
  // Two genuinely nonlinear coordinate fibers in a constant-density high-digit product.
  const n=12, L=6*(n-1)+1;let p=6*(n-1)*(L+1)+1;while(!isPrime(p))p++;
  const S=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)S.push(i+j*L);
  const quadruple=new Set();
  for(let i=-2*(n-1);i<=2*(n-1);i++)for(let j=-2*(n-1);j<=2*(n-1);j++)quadruple.add((i+L*j+p)%p);
  const missing=Array.from({length:p-1},(_,i)=>i+1).filter(x=>!quadruple.has(x));
  if(3*missing.length<p-1)throw Error("Missing-shift margin");
  // Use high(x)+high(y) so that fixing ANY other coordinate leaves the nonlinear digit map.
  const N=BigInt(S.length)**2n*BigInt(p),V=BigInt(p)**3n;
  return {connected_origin_graphs:connectivity,all_partial_additive_maps:partialMaps,exact_prime_field_linear_systems:linearSystems,
    paired_example:{p,domain_per_obstructed_axis:S.length,quadruple_difference_size:quadruple.size,
      missing_nonzero_shifts:missing.length,fixed_shifts:missing.slice(0,2),simultaneously_obstructed:N.toString(),
      ambient:V.toString()}};
}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+"\n");
