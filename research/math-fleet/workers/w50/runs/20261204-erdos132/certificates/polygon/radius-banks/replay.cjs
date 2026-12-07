function trim(v){while(v.length&&v.at(-1)===0)v.pop();return v}
function divide(a,b){const r=a.slice(),q=[];trim(r);while(r.length>=b.length){const d=r.length-b.length,c=r.at(-1);q[d]=c;for(let i=0;i<b.length;i++)r[d+i]=(r[d+i]||0)-c*b[i];trim(r)}return [Array.from({length:q.length},(_,i)=>q[i]||0),r]}
const cache=new Map();
function cyclotomic(n){if(cache.has(n))return cache.get(n);let p=Array(n+1).fill(0);p[0]=-1;p[n]=1;for(let i=1;i<n;i++)if(n%i===0){const result=divide(p,cyclotomic(i));if(result[1].length)throw Error("cyclotomic division");p=result[0]}cache.set(n,p);return p}
let seed=984773;
function rand(max){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%max}
const scale=65;
const directions=[[1,0,1],[3,4,5],[4,-3,5],[5,12,13],[-12,5,13],[-4,3,5]];
const radii=[1,4,7,8,10,12,14];
let trials=0,bankPairs=0,balancedComparisons=0,alignedComparisons=0,maxOrdered=0,maxLabels=0,maxBalanced=0,maxAligned=0,rows=0,ambientPairs=0;
for(const m of [3,5,7,9,11,15,21,25]){
  const phi=cyclotomic(m),deg=phi.length-1;
  const powers=Array.from({length:m},(_,j)=>{const v=Array(j+1).fill(0);v[j]=1;const r=divide(v,phi)[1];return Array.from({length:deg},(_,k)=>r[k]||0)});
  function value(u,v,k){const re=Array(deg),im=Array(deg),sum=u[0]**2+u[1]**2+v[0]**2+v[1]**2;
    const c=u[0]*v[0]+u[1]*v[1],d=u[1]*v[0]-u[0]*v[1],f=powers[(k+m)%m],b=powers[(m-k)%m];
    for(let i=0;i<deg;i++){re[i]=(i===0?sum:0)-c*(f[i]+b[i]);im[i]=-d*(f[i]-b[i])}
    return re.join(",")+";"+im.join(",")}
  for(let iter=0;iter<140;iter++){
    const k=2+rand(6),center=rand(2),aligned=iter%7===0;const bases=[],selected=[];
    for(let i=0;i<k;i++){const [x,y,h]=directions[aligned?0:rand(directions.length)];bases.push([radii[i]*x*(scale/h),radii[i]*y*(scale/h)]);let sites=[];for(let j=0;j<m;j++)if(rand(10)<7)sites.push(j);if(!sites.length)sites=[rand(m)];selected.push(sites)}
    const n=center+selected.reduce((s,e)=>s+e.length,0),counts=new Map(),banks=[];ambientPairs+=n*(n-1)/2;
    const record=d=>counts.set(d,(counts.get(d)||0)+1);
    for(let i=0;i<k;i++)for(let j=i;j<k;j++){
      const offsets=Array.from({length:m},(_,l)=>value(bases[i],bases[j],l));const occurrences=new Map(),exact=new Map();
      for(const t of offsets)occurrences.set(t,(occurrences.get(t)||0)+1);
      for(const a of selected[i])for(const b of selected[j])if(i!==j||a<b){const t=offsets[(a-b+m)%m];record(t);exact.set(t,(exact.get(t)||0)+1)}
      const min=i===j?(selected[i].length-1):Math.max(selected[i].length,selected[j].length);
      if(2*exact.size<min||Array.from(exact.values()).some(x=>x>n))throw Error("individual bank");
      banks.push({i,j,occurrences,exact});rows++;
    }
    if(center)for(let i=0;i<k;i++)for(const a of selected[i])record(value(bases[i],[0,0],a));
    let overlaps=0,S=0;for(let i=0;i<banks.length;i++){const left=banks[i];S+=left.exact.size;
      for(let j=0;j<i;j++){const right=banks[j];bankPairs++;let ord=0,labels=0;
        for(const [v,c] of left.occurrences){const o=right.occurrences.get(v)||0;ord+=c*o;labels+=o>0?1:0}
        let bal=radii[left.i]**2+radii[left.j]**2===radii[right.i]**2+radii[right.j]**2;
        if(bal){balancedComparisons++;maxBalanced=Math.max(maxBalanced,ord);if(ord>4)throw Error("balanced four")}
        if(aligned){alignedComparisons++;maxAligned=Math.max(maxAligned,labels);if(labels>2)throw Error("aligned two labels")}
        if(ord>8)throw Error("eight ordered comparisons");maxOrdered=Math.max(maxOrdered,ord);maxLabels=Math.max(maxLabels,labels);
        for(const v of left.exact.keys())overlaps+=right.exact.has(v)?1:0
      }
    }
    const R=Array.from(counts.values()).filter(x=>x<=n).length,D=counts.size;
    if(S>R+2*overlaps+(center?k:0))throw Error("rare bank charge");
    if(S*S>D*(S+2*overlaps))throw Error("incidence moment");
    if(4*S<(k+1)*(n-center)-2*k)throw Error("population order");
    let edges=Array.from(counts.values()).reduce((s,c)=>s+c,0);if(2*edges!==n*(n-1))throw Error("missed physical edge");trials++;
  }
}
const result={trials,oddOrders:[3,5,7,9,11,15,21,25],individualBanks:rows,bankComparisons:bankPairs,
 balancedComparisons,alignedComparisons,maxOrderedAcrossDifferentBanks:maxOrdered,maxSharedValues:maxLabels,
 maxBalancedOrdered:maxBalanced,maxAlignedSharedLabels:maxAligned,totalPhysicalUnorderedPairs:ambientPairs,
 arithmetic:"integer coefficients of 1 and i over Z[zeta_m], reduced modulo the monic cyclotomic polynomial; no rounded distances"};
console.log(JSON.stringify(result,null,2));
