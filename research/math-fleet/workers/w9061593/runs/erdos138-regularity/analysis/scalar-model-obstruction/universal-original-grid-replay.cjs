'use strict';
// Exact F_p linear algebra; each test uses a small prime, and all modular
// operations below remain exact JavaScript integers.
function pow(a,n,p){let r=1;while(n){if(n&1)r=r*a%p;a=a*a%p;n>>=1;}return r;}
function addScaled(v,w,c,p){if(!c)return;for(let i=0;i<v.length;i++)v[i]=(v[i]+c*w[i])%p;}
function zeros(n){return new Int32Array(n);}
function basis(n,p) {
  const rows=Array(n);
  let rank=0;
  function reduce(a) {
    const v=Int32Array.from(a);
    for(let i=0;i<n;i++)if(v[i]&&rows[i])addScaled(v,rows[i],p-v[i],p);
    return v;
  }
  function add(a) {
    const v=reduce(a),i=v.findIndex(x=>x!==0);
    if(i<0)return false;
    const inv=pow(v[i],p-2,p);
    for(let j=0;j<n;j++)v[j]=v[j]*inv%p;
    rows[i]=v;rank++;return true;
  }
  return {rows,reduce,add,rank:()=>rank};
}
function unit(n,i){const v=zeros(n);v[i]=1;return v;}
// Paths of length j supply canonical representations for their physical sum.
// Merging any next prefix into its canonical one adds a true j-term relation;
// pad by one same original mark h-j times to obtain an original h-law.
function rowSpace(sites,p,h){
  const N=sites.length,rel=basis(N,p);let previous=new Map([[0,[]]]);
  for(let j=1;j<=h;j++){
    const next=new Map();
    for(const [z,path] of previous)for(let i=0;i<N;i++){
      const t=(z+sites[i])%p,other=next.get(t);
      if(!other){next.set(t,[...path,i]);continue;}
      const v=zeros(N);v[i]=1;
      for(const k of path)v[k]++;
      for(const k of other)v[k]=(v[k]+p-1)%p;
      rel.add(v);
    }
    previous=next;
  }
  const free=Array.from({length:N},(_,k)=>k).filter(k=>!rel.rows[k]);
  const coords=sites.map((_,i)=>{const v=rel.reduce(unit(N,i));return Int32Array.from(free,k=>v[k]);});
  return {sites,rel,free,coords};
}
// Each echelon vector carries its actual expansion in genuine physical anchors.
function anchorSpan(dim,p) {
  const rows=Array(dim);
  function eliminate(vec){
    const v=Int32Array.from(vec),c=zeros(p);
    for(let j=0;j<dim;j++)if(v[j]&&rows[j]){
      const m=v[j];addScaled(v,rows[j].v,p-m,p);addScaled(c,rows[j].c,m,p);
    }
    return {v,c};
  }
  function add(vec,x){
    const {v,c}=eliminate(vec),i=v.findIndex(e=>e!==0);
    if(i<0)return;
    for(let j=0;j<p;j++)c[j]=(p-c[j])%p;
    c[x]=(c[x]+1)%p;
    const inv=pow(v[i],p-2,p);
    for(let j=0;j<dim;j++)v[j]=v[j]*inv%p;
    for(let j=0;j<p;j++)c[j]=c[j]*inv%p;
    rows[i]={v,c};
  }
  return {eliminate,add};
}
function coordinate(id,i,p){return Math.floor(id/(p**i))%p;}
function fiberGroups(E,i,p,h){
  const groups=new Map(),step=p**i;
  for(const id of E){const x=coordinate(id,i,p),ctx=id-x*step;if(!groups.has(ctx))groups.set(ctx,[]);groups.get(ctx).push(x);}
  return [...groups].map(([ctx,sites])=>{sites.sort((a,b)=>a-b);return {ctx,space:rowSpace(sites,p,h)};});
}
function oneAxis(E,i,p,h,budget){
  const fibers=fiberGroups(E,i,p,h),step=p**i,selected=[];
  for(const {space} of fibers)space.span=anchorSpan(space.free.length,p);
  for(;;) {
    let count=0,score=zeros(p);
    for(const {space} of fibers)space.sites.forEach((x,j)=>{
      if(space.span.eliminate(space.coords[j]).v.some(z=>z!==0)){score[x]++;count++;}
    });
    if(count<=budget)break;
    const best=score.indexOf(Math.max(...score));
    if(score[best]===0)throw Error('uncovered state has no positive actual rank gain');
    selected.push(best);
    for(const {space} of fibers){const j=space.sites.indexOf(best);if(j>=0)space.span.add(space.coords[j],best);}
  }
  const maps=new Map(),next=[];
  for(const {ctx,space} of fibers)space.sites.forEach((x,j)=>{
    const {v,c}=space.span.eliminate(space.coords[j]);if(v.some(z=>z!==0))return;
    const proof=[];
    c.forEach((weight,ax)=>{if(weight)proof.push([ctx+step*ax,weight]);});
    const pos=ctx+step*x;
    next.push(pos);maps.set(pos,proof);
  });
  return {next,maps,selected,maxRowDimension:Math.max(...fibers.map(t=>t.space.free.length))};
}
function globalUniversal(E,n,p,h){
  const index=new Map(E.map((v,i)=>[v,i])),rel=basis(E.length,p);
  for(let a=0;a<n;a++)for(const {ctx,space} of fiberGroups(E,a,p,h)){
    const indices=space.sites.map(z=>index.get(ctx+z*p**a));
    for(const row of space.rel.rows)if(row){
      const v=zeros(E.length);row.forEach((c,j)=>{v[indices[j]]=c;});rel.add(v);
    }
  }
  return {index,rel};
}
function runCase(label,p,n,h,eps,chosen){
  for(let j=2;j*j<=p;j++)if(p%j===0)throw Error('host is not prime');
  const E=Array.from({length:p**n},(_,j)=>j).filter(id=>chosen(Array.from({length:n},(_,i)=>coordinate(id,i,p))));
  const canonical=globalUniversal(E,n,p,h),size=E.length,rules=Array(n),axes=Array(n),maxRow=Array(n);
  let T=E;
  for(let i=n-1;i>=0;i--){
    const d=oneAxis(T,i,p,h,Math.floor(eps*size/n));
    T=d.next;rules[i]=d.maps;axes[i]=d.selected;maxRow[i]=d.maxRowDimension;
  }
  const leaves=new Set();
  for(const site of T){
    let terms=new Map([[site,1]]);
    for(let i=0;i<n;i++){
      const next=new Map();
      for(const [old,w] of terms){
        const representation=rules[i].get(old);if(!representation)throw Error('missing intermediate original node');
        for(const [key,v] of representation)next.set(key,((next.get(key)||0)+w*v)%p);
      }
      terms=new Map([...next].filter(z=>z[1]!==0));
    }
    const residual=unit(size,canonical.index.get(site));
    for(const [leaf,w] of terms){
      if(!canonical.index.has(leaf)||axes.some((A,i)=>!A.includes(coordinate(leaf,i,p))))throw Error('leaf is not a genuine physical grid mark');
      const j=canonical.index.get(leaf);residual[j]=(residual[j]+p-w)%p;leaves.add(leaf);
    }
    if(canonical.rel.reduce(residual).some(z=>z!==0))throw Error('some admissible original Freiman map contradicts the output identity');
  }
  if(T.length<(1-eps)*size)throw Error('excessive missing original mass');
  return {label,p,n,h,epsilon:eps,marks:size,retained:T.length,allOriginalScalarFreimanDimension:size-canonical.rel.rank(),actualAnchorLists:axes,largestActualRowDimension:maxRow,distinctMarkedLeaves:leaves.size,fullGlobalQuotientIdentities:T.length};
}
function report(){
  return [
    runCase('dense two-axis irregular domain',17,2,6,.12,([x,y])=>(3*x*x+5*x*y+y*y+11)%17<10),
    runCase('three-axis irregular domain',7,3,6,.15,([x,y,z])=>(x*x+3*y+2*z*z+x*z)%7<4),
    runCase('two-axis sparse shifted tag fibers',67,2,6,.12,([x,y])=>y<27&&[0,1,7,15].includes((x+67-(y*y+2*y)%67)%67)),
    runCase('independently nonlinear coordinate digits',127,2,6,.2,([x,y])=>[0,1,8,9,16,17].includes(x)&&[0,1,8,9,16,17].includes(y))
  ];
}
const result=report();
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(result,null,2)+'\n');
