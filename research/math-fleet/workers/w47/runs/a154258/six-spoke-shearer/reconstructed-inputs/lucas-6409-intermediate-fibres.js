"use strict";
function intermediateFibres(p0,q0,D,c,parity){
 const p=Number(p0),q=BigInt(q0),n=D/c,T=2*D,W=2**32,mask=BigInt(W-1),c21=2**21-1;
 if(!Number.isInteger(n)||!Number.isSafeInteger(p)||p<=0||p>=10000000)throw Error("domain");
 function residues(m){let f=[0n,1n];for(let i=2;i<=T+1;i++)f[i]=(f[i-2]+f[i-1])%m;
 if(f[T]||f[T+1]!==1n)throw Error("period");return f.slice(0,T);}
 const sm=residues(BigInt(p)).map(Number),lg=residues(q);
 const smSq=sm.map(v=>v*v%p),lgSq=lg.map(v=>v*v%q);
 const lo=v=>Number(v&mask),hi=v=>Number(v>>32n&BigInt(c21));
 const qlo=lo(q),qhi=hi(q),alo=lg.map(lo),ahi=lg.map(hi),blo=lgSq.map(lo),bhi=lgSq.map(hi);
 const cell=(r,j)=>Array.from({length:n},(_,k)=>2*(r+c*k)+j);
 const rows=Array.from({length:c},(_,x)=>cell(x,0)),cols=Array.from({length:c},(_,x)=>cell(x,parity).sort((s,t)=>lgSq[s]<lgSq[t]?-1:lgSq[s]>lgSq[t]?1:0));
 const sf=new Uint32Array(p),sBins=new Uint32Array(Math.min(p,n*n)),N=n*n,base=2**Math.ceil(Math.log2(N+1));
 const profile=[],hist={},maxGlobal={small:0,large:0,union:0};let pairs=0;
 for(let x=0;x<c;x++)for(let y=0;y<c;y++){
  const I=rows[x],J=cols[y],map=new Map(),cut=[];
  let count=0,ma=0,mb=0;
  for(let i=0;i<n;i++){const u=I[i],lim=q-lg[u];let l=0,h=n;while(l<h){let v=(l+h)>>>1;if(lgSq[J[v]]<lim)l=v+1;else h=v;}cut[i]=l;
   for(let j=0;j<n;j++){const t=J[j];let sv=sm[u]+smSq[t];if(sv>=p)sv-=p;if(!sf[sv])sBins[count++]=sv;const a=++sf[sv];if(a>ma)ma=a;
    const carry=j>=l?1:0,z=alo[u]+blo[t]-carry*qlo,up=(ahi[u]+bhi[t]-carry*qhi+Math.floor(z/W))&c21,key=up*W+(z>>>0);
    let val=map.get(key);if(val===undefined)val=base+i*n+j;else{
      const ij=val%base,pi=Math.floor(ij/n),pj=ij%n;
      if(lg[I[pi]]+lgSq[J[pj]]-(pj>=cut[pi]?q:0n)!==lg[u]+lgSq[t]-(carry?q:0n))throw Error("53-bit hash collision");
      val+=base;
    }map.set(key,val);mb=Math.max(mb,Math.floor(val/base));
   }
  }
  const topA=Array.from({length:ma+1},()=>[]),topB=Array.from({length:mb+1},()=>[]);
  for(let j=0;j<count;j++){let v=sBins[j],freq=sf[v];if(topA[freq].length<mb+1)topA[freq].push([v,freq]);}
  for(const val of map.values()){let freq=Math.floor(val/base);if(topB[freq].length>=ma+1)continue;
     const ij=val%base,pi=Math.floor(ij/n),pj=ij%n;
     const r=lg[I[pi]]+lgSq[J[pj]]-(pj>=cut[pi]?q:0n);topB[freq].push([r,freq]);}
  const aList=topA.reverse().flat().slice(0,mb+1),bList=topB.reverse().flat().slice(0,ma+1);
  const smallset=new Set(aList.map(z=>z[0])),over=new Map(aList.map(z=>[z[0],new Map()]));
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){const u=I[i],t=J[j];let v=sm[u]+smSq[t];if(v>=p)v-=p;if(!smallset.has(v))continue;
   const w=lg[u]+lgSq[t]-(j>=cut[i]?q:0n),o=over.get(v);o.set(w,(o.get(w)||0)+1);}
  let best=0,na=null,nb=null;
  for(const [v,a] of aList)for(const [w,b] of bList){const u=a+b-(over.get(v).get(w)||0);if(u>best){best=u;na=v;nb=w;}}
  const row={x,y,small:ma,large:mb,union:best};profile.push(row);const k=[ma,mb,best].join(",");hist[k]=(hist[k]||0)+1;
  if(best>maxGlobal.union)Object.assign(maxGlobal,{union:best,extremal_cell:[x,y],small_target:String(na),large_target:String(nb)});
  maxGlobal.small=Math.max(maxGlobal.small,ma);maxGlobal.large=Math.max(maxGlobal.large,mb);
  for(let j=0;j<count;j++)sf[sBins[j]]=0;pairs+=N;
 }
 if(pairs!==D*D)throw Error("pair mismatch");
 return {order:D,fixed_core:c,free_product:n,parity,denominator:n*n,ordered_pairs:pairs,cells:c*c,maximum:maxGlobal,cell_histogram:hist,cell_data:profile};
}
if(typeof module!=="undefined")module.exports={intermediateFibres};
