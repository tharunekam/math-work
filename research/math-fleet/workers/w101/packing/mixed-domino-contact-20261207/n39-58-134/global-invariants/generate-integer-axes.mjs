import fs from 'node:fs';

const cases = JSON.parse(fs.readFileSync(new URL('./profile-certificates.json', import.meta.url))).profiles;
function physicalLines(W,H,side,seed,cap=100000){
 const n=W.length,R=side,row=Array(R).fill(0),wt=Array(R).fill(0);let state=seed>>>0;
 const next=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296);
 const shuffle=a=>{for(let j=a.length-1;j>0;j--){const i=Math.floor(next()*(j+1));[a[i],a[j]]=[a[j],a[i]];}return a;};
 for(const i of Array.from({length:n},(_,i)=>i).sort((a,b)=>W[b]-W[a])){
   const slots=shuffle(Array.from({length:R},(_,r)=>r)).sort((a,b)=>wt[a]-wt[b]);
   for(let k=0;k<H[i];k++){row[slots[k]]|=1<<i;wt[slots[k]]+=W[i];}
 }
 let best=Infinity,stale=0;const bits=v=>{let a=[];while(v){const bit=v&-v;a.push(31-Math.clz32(bit));v^=bit;}return a};
 for(let it=0;it<cap;it++){
  let hi=[],lo=[],exact=[];for(let r=0;r<R;r++)(wt[r]>side?hi:wt[r]<side?lo:exact).push(r);
  if(!hi.length)return {success:true,iterations:it,masks:row};
  let error=hi.reduce((s,i)=>s+wt[i]-side,0);if(error<best){best=error;stale=0;}else ++stale;
  const pick=a=>a[Math.floor(next()*a.length)];let a,b,q=next();
  if(q<.45){a=pick(hi);b=pick(lo);}else if(q<.80&&exact.length){a=pick(next()<.5?hi:lo);b=pick(exact);}else{a=Math.floor(next()*R);b=Math.floor(next()*R);}
  if(a===b)continue;
  const common=row[a]&row[b],ex=row[a]^row[b],inds=shuffle(bits(ex)),cw=bits(common).reduce((s,i)=>s+W[i],0),total=wt[a]+wt[b];
  const max=total-2*cw, dp=new Int32Array(max+1);dp.fill(-1);dp[0]=0;
  for(const i of inds){const w=W[i];for(let t=max;t>=w;t--)if(dp[t-w]>=0&&(dp[t]<0||next()<.2))dp[t]=dp[t-w]|(1<<i);}
  const scores=[];let objective=Infinity;
  for(let s=0;s<=max;s++)if(dp[s]>=0){let e=Math.abs(cw+s-side)+Math.abs(total-cw-s-side);if(e<objective){objective=e;scores.length=0;}if(e===objective)scores.push(s);}
  let rr=pick(scores);if(stale>700&&next()<.05){let tolerance=Math.abs(wt[a]-side)+Math.abs(wt[b]-side)+4;const alternatives=[];for(let s=0;s<=max;s++)if(dp[s]>=0&&Math.abs(cw+s-side)+Math.abs(total-cw-s-side)<=tolerance)alternatives.push(s);rr=pick(alternatives);}
  row[a]=common|dp[rr];row[b]=common|(ex^dp[rr]);wt[a]=cw+rr;wt[b]=total-wt[a];
 }
 return {success:false,best};
}
function rankOverPrime(rows,labels,p=101){
 const basis=[],witness=[];for(let i=0;i<rows.length;i++){let v=labels.map(k=>+rows[i].includes(k));for(let j=0;j<labels.length;j++){
   if(!v[j])continue; if(basis[j]){const a=v[j];for(let t=j;t<labels.length;t++)v[t]=(v[t]-a*basis[j][t]+p*p)%p;}
   else{let inv=1;while((v[j]*inv)%p!==1)inv++;basis[j]=v.map(x=>(x*inv)%p);witness.push(i);break;}
 }}return {rank:witness.length,witness};}
const results = cases.map(z => {
  const result = {id:z.id,rotationMask:z.rotationMask};
  for (const [axis,parallel,perpendicular] of [
    ['horizontal',z.widths,z.heights],['vertical',z.heights,z.widths]
  ]) {
    const seed = 1;
    const trial = physicalLines(parallel,perpendicular,134,seed);
    if (!trial.success) throw Error('Failed to balance ' + z.id + '/' + axis);
    const sections = trial.masks.map(m => z.labels.filter((k,i) => (m>>i)&1));
    result[axis]={seed,iterations:trial.iterations,sections,...rankOverPrime(sections,z.labels)};
  }
  return result;
});
process.stdout.write(JSON.stringify(results)+'\n');
