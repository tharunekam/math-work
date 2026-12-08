"use strict";
function powMod(a,n,m){let x=1n;for(;n;n>>=1n,a=a*a%m)if(n&1n)x=x*a%m;return x;}
function prp(n,b){let h=n-1n,s=0;while(!(h&1n)){s++;h>>=1n;}let y=powMod(b,h,n);if(y===1n||y===n-1n)return true;for(let j=1;j<s;j++){y=y*y%n;if(y===n-1n)return true;}return false;}
function eligible(x,y){return Boolean((x|y)&1n);}
function sieveSmall(n){const seen=new Uint8Array(n+1),out=[];for(let i=2;i<=n;i++){if(seen[i])continue;out.push(i);if(i*i<=n)for(let k=i*i;k<=n;k+=i)seen[k]=1;}return out;}
function scanRoot(row,depth=85){
  const m=BigInt(row.m),M=m*m,B=BigInt(row.B),f=[0n,1n];
  for(let i=2;i<=depth;i++)f.push(f[i-1]+f[i-2]);
  const targets=new Map();
  for(let i=2;f[i]<=B;i++)for(let j=2;f[i]+f[j]**2n<=B;j++)if(eligible(f[i],f[j])){
    const u=Number(f[i]+f[j]**2n);if(!targets.has(u))targets.set(u,[i,j]);
  }
  if(targets.size!==row.targets)throw Error("target inventory differs");
  const pools=new Map();
  for(let s=2;s<=depth;s++)for(let t=2;t<=depth;t++){
    if(!eligible(f[s],f[t]))continue;
    const H=f[s]+f[t]**2n;if(H>=M/2n)continue;
    for(const [u] of targets){const D=H-BigInt(u);if(D<=B||(D&1n))continue;
      let group=pools.get(D);if(!group)pools.set(D,group=new Map());
      if(!group.has(u))group.set(u,[s,t]);
    }
  }
  const ps=sieveSmall(1400).slice(1).map(Number),mods=ps.map(q=>Number(M%BigInt(q))),remain=new Set(targets.keys());
  let tests=0,sieved=0;const groups=[], failed=new Set();
  while(remain.size){
    const ranked=[];
    for(const [D,g] of pools){if(failed.has(D))continue;let cover=0;for(const u of g.keys())if(remain.has(u))cover++;if(cover)ranked.push([D,g,cover]);}
    ranked.sort((a,b)=>b[2]-a[2]||(a[0]<b[0]?-1:1));
    let hit=false;
    for(const [D,g] of ranked){
      failed.add(D);let good=true;for(let i=0;i<ps.length;i++)if(D%BigInt(ps[i])===BigInt(mods[i])){good=false;break;}if(!good){sieved++;continue;}
      const v=M-D;tests++;if(!prp(v,2n)||!prp(v,3n)||!prp(v,5n))continue;
      const rows=[];for(const [u,[s,t]] of g){if(!remain.has(u))continue;remain.delete(u);rows.push({u,i:targets.get(u)[0],j:targets.get(u)[1],s,t});}
      groups.push({displacement:String(D),r:String(v),rows});hit=true;break;
    }
    if(!hit)break;
  }
  return {B:row.B,m:row.m,status:"PROBABLE_CANDIDATES_PENDING_PRIME_CERTIFICATES",indices_through:depth,separate_residuals:groups.length,covered:targets.size-remain.size,uncovered:[...remain],strong_tests:tests,trial_exclusions:sieved,groups};
}
if(typeof module!=="undefined")module.exports={scanRoot};
