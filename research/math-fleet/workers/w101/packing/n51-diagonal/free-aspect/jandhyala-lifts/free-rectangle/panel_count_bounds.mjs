/** Integral lower/upper bounds for minimum panel count. The dual inequalities
 * and the selected physical partition are verified with integer arithmetic.
 * Floating-point simplex is used only to find promising dual weights. */
export function panelBounds(rows, target, maxPivots=300){
  const full=BigInt('0x'+target),labels=[];for(let q=full;q;q&=q-1n)labels.push(q&-q);
  const n=labels.length, masks=rows.map(v=>BigInt('0x'+v[2]));
  const cols=masks.map(m=>labels.flatMap((bit,k)=>(m&bit)?[k]:[]));
  if(masks.some(m=>m===0n||(m&~full)!==0n))throw Error('Panel outside inventory');
  const units=labels.map(b=>masks.indexOf(b));
  if(units.some(i=>i<0))throw Error('Singleton panel missing');
  const B=Array.from({length:n},(_,i)=>Float64Array.from({length:n},(_,j)=>+(i===j)));
  const basis=units.slice(),rhs=new Float64Array(n).fill(1),price=new Float64Array(n);
  let pivots=0;const visited=new Set(),eps=1e-8;
  for(;pivots<maxPivots;pivots++){
    price.fill(0);for(const r of B)for(let j=0;j<n;j++)price[j]+=r[j];
    let best=1+eps,enter=-1;
    for(let j=0;j<cols.length;j++){let v=0;for(const k of cols[j])v+=price[k];if(v>best){best=v;enter=j;}}
    if(enter<0)break;
    const d=B.map(r=>cols[enter].reduce((v,k)=>v+r[k],0));let leave=-1,bound=Infinity;
    for(let i=0;i<n;i++)if(d[i]>eps){let z=rhs[i]/d[i];if(z<bound-eps||(Math.abs(z-bound)<=eps&&(leave<0||basis[i]<basis[leave]))){bound=z;leave=i;}}
    if(leave<0||bound < -1e-6)break;
    basis[leave]=enter;const key=basis.join('/');if(visited.has(key))break;visited.add(key);
    const row=B[leave],p=d[leave];for(let j=0;j<n;j++)row[j]/=p;rhs[leave]=Math.max(0,bound);
    for(let i=0;i<n;i++)if(i!==leave){for(let j=0;j<n;j++)B[i][j]-=d[i]*row[j];rhs[i]-=d[i]*rhs[leave];}
  }
  price.fill(0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)price[j]+=B[i][j];
  let weights=Array.from(price,x=>Math.floor(1000000*x));
  if(weights.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1e9))weights=Array(n).fill(0);
  const sums=cols.map(c=>c.reduce((z,k)=>z+weights[k],0)),scale=Math.max(1000000,...sums);
  const lower=Math.ceil(weights.reduce((v,w)=>v+w,0)/scale);
  const value=new Float64Array(cols.length);basis.forEach((id,i)=>value[id]=rhs[i]);
  let best=units.slice();const idx=cols.map((_,i)=>i);
  for(let seed=0;seed<16;seed++){
    const order=idx.slice().sort((a,b)=>{
      const mix=j=>((Math.imul(j+seed+1,2654435761) ^ Math.imul((j+17)*(seed+1),1597334677))>>>0)/4294967296;
      const f=j=>cols[j].length*(seed%3+1)+(seed%4+1)*value[j]+(seed?2.5*mix(j):0);
      return f(b)-f(a);
    });
    let m=0n;const picked=[];for(let id of order)if(!(m&masks[id])){picked.push(id);m|=masks[id];}
    if(m!==full)throw Error('Incomplete greedy partition');
    if(picked.length<best.length)best=picked;
  }
  let used=0n;for(const i of best){if(used&masks[i])throw Error('Panel overlap');used|=masks[i];}
  if(used!==full||lower>best.length||sums.some(v=>v>scale))throw Error('Integer certificate invalid');
  return {lower,upper:best.length,ids:best,pivots,scale,weights};
}
