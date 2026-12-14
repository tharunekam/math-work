function experiment(){
 const mod=(x,p)=>((x%p)+p)%p, norm=(x,y)=>x*x-x*y+y*y, gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const roots=p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0);
 const specs=[[[7,13,19],2,64],[[7,31,127],2,64],[[13,73,193],2,64],[[7,13,19,31],2,128],[[7,19,37,73],2,128],[[7,13,19],3,96],[[7,31,127],3,96],[[7,13,19,31],3,256]];
 const rows=[],coordinates=[];
 for(const [ps,q,n] of specs){
  const P=ps.reduce((a,b)=>a*b,1), R=Math.ceil(Math.sqrt(2*P)), M=Math.ceil(2*R/Math.sqrt(3));
  const rr=ps.map(roots);
  for(const shift of [0,1]){
   const pool=[];
   for(let x=-M;x<=M;x++)for(let y=-M;y<=M;y++){
    const N=norm(x,y);if(N>R*R)continue;
    let tag=0,ot=0,ok=true;
    for(let j=0;j<ps.length;j++){
     const p=ps[j],u=mod(x+rr[j][0]*y-shift*(j+1),p),v=mod(x+rr[j][1]*y+shift*(2*j+1),p);
     if((u<q)===(v<q)){ok=false;break}
     const side=u<q?0:1,offset=side?v:u;
     tag+=side;ot+=offset;
    }
    if(ok)pool.push([x,y,N,tag,ot]);
   }
   pool.sort((a,b)=>a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
   const colors=[a=>mod(a[0]+a[1],2),a=>mod(a[3],2),a=>mod(a[3]+a[4],2),a=>a[0]>0||a[0]===0&&a[1]>0?1:0];
   for(let ci=0;ci<colors.length;ci++){
    const f=colors[ci],A=pool.filter(a=>f(a)===0).slice(0,n),B=pool.filter(a=>f(a)===1).slice(0,n);
    if(A.length!==n||B.length!==n){rows.push({ps,q,n,shift,ci,skipped:true,pool:pool.length});continue}
    const palette=new Set, hist=Array(ps.length+1).fill(0),mom=ps.map(()=>0),maskHist={},maxPin=0;let g=0, maxD=0, minPin=n, largestPin=0, opposite=0;
    for(const a of A){
     const pinned=new Map;
     for(const b of B){
      const d=norm(a[0]-b[0],a[1]-b[1]);if(d<=0)throw Error("overlap");
      palette.add(d);g=gcd(g,d);maxD=Math.max(maxD,d);pinned.set(d,(pinned.get(d)||0)+1);
      let s=0,mask=0;
      for(let j=0;j<ps.length;j++){
       const p=ps[j],u1=mod(a[0]+rr[j][0]*a[1]-shift*(j+1),p),v1=mod(a[0]+rr[j][1]*a[1]+shift*(2*j+1),p);
       const u2=mod(b[0]+rr[j][0]*b[1]-shift*(j+1),p),v2=mod(b[0]+rr[j][1]*b[1]+shift*(2*j+1),p);
       const same=(u1<q)===(u2<q);if(!same)opposite++;
       if(d%p===0){if(!same||!(u1===u2||v1===v2))throw Error("local");s++;mom[j]++;mask|=1<<j}
       else if(u1===u2||v1===v2)throw Error("factor");
      }
      hist[s]++;maskHist[mask]=(maskHist[mask]||0)+1;
     }
     minPin=Math.min(minPin,pinned.size);largestPin=Math.max(largestPin,...pinned.values());
    }
    const sorted=[...palette].sort((a,b)=>a-b);
    // Distinct implementation: squared norm via (2x-y)^2+3y^2, full edge enumeration in reverse.
    const replay=new Set;for(const b of B)for(const a of A){const u=2*(a[0]-b[0])-(a[1]-b[1]),v=a[1]-b[1];replay.add((u*u+3*v*v)/4)}
    if(replay.size!==palette.size||sorted.some(d=>!replay.has(d)))throw Error("replay");
    // weighted t=2 moment and tensor row sum bound for each subset (injectivity checked).
    const residues=new Set([...A,...B].map(a=>`${mod(a[0],P)},${mod(a[1],P)}`));if(residues.size!==2*n)throw Error("CRT injection");
    const moment=hist.reduce((s,v,i)=>s+v*2**i,0),rowBound=ps.reduce((s,p)=>s*(2*q*(p-q)+p-1),1);
    if(moment>n*rowBound)throw Error("moment bound");
    let digest=2166136261>>>0;for(const d of sorted){digest=Math.imul(digest^d,16777619)>>>0}
    const id=rows.length;
    rows.push({id,ps,q,n,shift,ci,P,pool:pool.length,K:palette.size,g,maxD,maxRadiusSq:Math.max(...A.map(a=>a[2]),...B.map(a=>a[2])),minPin,largestPin,hist,mom,maskHist,opposite,moment,rowBound,digest:digest.toString(16)});
    coordinates.push({id,A:A.map(a=>a.slice(0,2)),B:B.map(a=>a.slice(0,2))});
   }
  }
 }
 const controls=[];for(const n of [...new Set(specs.map(a=>a[2]))]){
  const pool=[];for(let x=-32;x<=32;x++)for(let y=-32;y<=32;y++)pool.push([x,y,norm(x,y)]);
  pool.sort((a,b)=>a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);const A=pool.filter(a=>mod(a[0]+a[1],2)===0).slice(0,n),B=pool.filter(a=>mod(a[0]+a[1],2)===1).slice(0,n),s=new Set;for(const a of A)for(const b of B)s.add(norm(a[0]-b[0],a[1]-b[1]));controls.push({n,K:s.size});
 }
 return {rows,controls,coordinates};
}
console.log(JSON.stringify(experiment(),null,2));
