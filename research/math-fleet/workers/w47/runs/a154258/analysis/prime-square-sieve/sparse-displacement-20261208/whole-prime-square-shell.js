"use strict";
function buildWholeShell(root, seeds) {
  const m=BigInt(root.m), square=m*m, bound=2n*m, high=square/2n+bound;
  const f=[0n,1n];while(f.at(-1)<=high)f.push(f.at(-1)+f.at(-2));
  const pool=new Map(),domain=new Map(),axes=new Map();
  const addAxis=(key,u)=>{if(!axes.has(key))axes.set(key,new Set());axes.get(key).add(u);};
  for(let j=2;f[j]**2n+1n<=high;j++){
    const ss=f[j]**2n;
    for(let i=2;i<f.length;i++){const h=f[i]+ss;if(h>high)break;if(((f[i]|f[j])&1n)===0n)continue;
      if(!pool.has(h))pool.set(h,[i,j]);
      if(h<=bound){if(!domain.has(h))domain.set(h,[i,j]);addAxis("i"+i,h);addAxis("j"+j,h);}
    }
  }
  const remaining=new Set(domain.keys()),groups=[],tested=new Map(),primes=[];
  const pr=new Uint8Array(1501);for(let x=2;x<pr.length;x++)if(!pr[x]){if(x>2)primes.push(BigInt(x));for(let y=x*x;y<pr.length;y+=x)pr[y]=1;}
  const mod=primes.map(p=>square%p);let testedStrong=0;
  function prime(D){
    if(D===0n||D%2n||D>square/2n)return false;if(tested.has(D))return tested.get(D);
    const v=square-D;let good=true;
    for(let i=0;i<primes.length;i++)if(((D%primes[i])+primes[i])%primes[i]===mod[i]){good=false;break;}
    if(good){testedStrong++;good=prp(v,2n)&&prp(v,3n)&&prp(v,5n);}
    tested.set(D,good);return good;
  }
  function assign(D){
    const members=[];
    for(const u of remaining){const h=u+D,al=pool.get(h);if(!al)continue;
      const given=domain.get(u);members.push([String(u),...given,...al]);remaining.delete(u);}
    if(members.length)groups.push({D:String(D),p:String(square-D),members});
    return members.length;
  }
  for(const g of seeds)if(prime(BigInt(g.displacement)))assign(BigInt(g.displacement));
  let axesUsed=0;
  while(remaining.size&&axes.size){
    let best=null,size=0;
    for(const [id,set] of axes){let k=0;for(const u of set)if(remaining.has(u))k++;if(k>size){best=id;size=k;}}
    if(!best)break;axes.delete(best);
    const j=Number(best.slice(1)),squared=best[0]==="j",old=squared?f[j]**2n:f[j],op=[];
    for(let i=2;i<f.length;i++){
      const val=squared?f[i]**2n:f[i];if(val>square/2n)break;
      if(i!==j&&(val-old)%2n===0n)op.push(val-old);
    }
    op.sort((x,y)=>{const a=x<0n?-x:x,b=y<0n?-y:y;return a<b?-1:a>b?1:0;});
    for(const D of op)if(prime(D)){if(!assign(D))throw Error("expected an active axis");axesUsed++;break;}
  }
  const leftAfterAxes=remaining.size;
  const available=[...pool.keys()].sort((a,b)=>a<b?-1:a>b?1:0);
  while(remaining.size){
    const u=remaining.values().next().value;let found=false;
    for(const h of available){const D=h-u;if(prime(D)){assign(D);found=true;break;}}
    if(!found)throw Error("no competing probable prime for target "+u);
  }
  return {root,domain:domain.size,distinct_candidates:groups.length,axis_count:axesUsed,
    remaining_after_axes:leftAfterAxes,distinct_displacements_tested:tested.size,strong_screened:testedStrong,
    status:"Complete original witness arithmetic; each residual requires its own primality certificate",groups};
}
function prp(n,b){let h=n-1n,s=0;while(!(h&1n)){s++;h>>=1n;}
  let x=1n,a=b;for(;h;h>>=1n,a=a*a%n)if(h&1n)x=x*a%n;
  if(x===1n||x===n-1n)return true;
  for(let i=1;i<s;i++){x=x*x%n;if(x===n-1n)return true;}return false;
}
module.exports={buildWholeShell};
