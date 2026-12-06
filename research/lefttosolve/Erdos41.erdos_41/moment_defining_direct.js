'use strict';
// Independent ordinary three-sum insertion check on all original (unnormalized) subsets.
// Usage: node moment_defining_direct.js 5 7 11 [13]
function check(p) {
  const mod=x=>((x%p)+p)%p, n=p**3, curve=Array.from({length:p},(_,a)=>[a,a*a%p,a**3%p]);
  const key=(x,y,z)=>mod(x)+p*(mod(y)+p*mod(z));
  const oldCurve=new Set(curve.map(v=>key(...v)));
  const off=[];for(let i=0;i<n;i++)if(!oldCurve.has(i))off.push([i%p,Math.floor(i/p)%p,Math.floor(i/p**2)]);
  const counts=Array.from({length:p+1},()=>Array(p+1).fill(0)), depth=new Uint8Array(2**p);
  for(let mask=0;mask<2**p;mask++) {
    const a=curve.filter((_,i)=>mask&(1<<i)),k=a.length;
    const stamp=new Int32Array(n);const pair=[];
    for(let i=0;i<k;i++)for(let j=i;j<k;j++){
      const x=a[i][0]+a[j][0],y=a[i][1]+a[j][1],z=a[i][2]+a[j][2];
      pair.push([x,y,z]);
      for(let l=j;l<k;l++){const s=key(x+a[l][0],y+a[l][1],z+a[l][2]);if(stamp[s])throw Error('curve collision');stamp[s]=-1;}
    }
    function legal(w,t) {
      const [x,y,z]=w;
      function use(u,v,j){const h=key(u,v,j);if(stamp[h]===-1||stamp[h]===t)return false;stamp[h]=t;return true;}
      for(const [a,b,c] of pair)if(!use(a+x,b+y,c+z))return false;
      for(const [a0,b0,c0] of a)if(!use(a0+2*x,b0+2*y,c0+2*z))return false;
      return use(3*x,3*y,3*z);
    }
    let defines=true;
    for(let i=0;i<off.length && defines;i++)if(legal(off[i],i+1))defines=false;
    if(defines){
      let best=p;for(let bits=mask;bits;bits&=bits-1)best=Math.min(best,depth[mask^(bits&-bits)]);
      depth[mask]=1+best;
    }
    counts[k][depth[mask]]++;
  }
  return {prime:p,histogram:counts.flatMap((row,k)=>row.flatMap((n,d)=>n?[[k,d,n]]:[]))};
}
if(typeof module!=='undefined'&&require.main===module)for(const p of process.argv.slice(2))console.log(JSON.stringify(check(Number(p))));
