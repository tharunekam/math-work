const start = 7749922993964328243187816621n;
const old = 73, length = 189, arm = 94;
const prime = n => n > 1 && Array.from({length: Math.floor(Math.sqrt(n))-1}, (_,i) => i+2).every(d => n%d !== 0);
const primes = n => Array.from({length:n-1}, (_,i)=>i+2).filter(prime);
const residue = p => Number((BigInt(p)-start % BigInt(p))%BigInt(p));
const members = Array.from({length}, (_,i)=> i+1);
const oldPrimes = primes(old);
if (!members.every(i => oldPrimes.some(p => i%p === residue(p)))) throw Error('old covering certificate');
const choose = (n,k) => k<0 || k>n ? 0 : k===0 ? 1 : choose(n-1,k-1)*n/k;
function* subsets(xs,k,j=0,held=[]) {
  if (held.length===k) {yield [...held]; return;}
  for(let i=j;i<=xs.length-(k-held.length);i++){held.push(xs[i]);yield* subsets(xs,k,i+1,held);held.pop();}
}
const mod = (a,m) => (a%m+m)%m;
function position(classes) {
  let n=0n, step=1n;
  for(const [p,offset] of classes){
    const prime=BigInt(p),target=BigInt(offset);
    let j=0n;while(mod(n+j*step,prime)!==mod(-target,prime)) j++;
    n+=j*step;step*=prime;
  }
  return {n,step};
}
function certify(cut,stock,marks,newPrimes) {
  const classes=new Map(oldPrimes.map(p=>[p,residue(p)]));
  for(const p of oldPrimes.filter(p=>marks.some(d=>d%p===classes.get(p)))){
    if(p<=cut) throw Error('prefix survival');
    let b=0;while(marks.some(d=>d%p===b)) b++;
    if(b>=p) throw Error('missing free row');
    classes.set(p,b);
  }
  const available=[...newPrimes];
  for(const e of members.filter(e=>!marks.includes(e)&&![...classes].some(([p,b])=>e%p===b))){
    if([...classes].some(([p,b])=>e%p===b)) continue;
    const j=available.findIndex(q=>marks.every(d=>d%q!==e%q));
    if(j<0) throw Error('ran out of reserve rows');
    const [q]=available.splice(j,1);classes.set(q,e%q);
  }
  for(const q of available){let b=0;while(marks.some(d=>d%q===b))b++;classes.set(q,b);}
  const A=marks[0];
  const {n,step}=position(classes);
  if(BigInt(A)+n===0n || n+BigInt(length)>=step)throw Error('wrapped finite witness');
  const units=members.filter(i=>[...classes].every(([p,b])=>i%p!==b));
  if(units.join(',')!==marks.join(','))throw Error('sitewise survivor mismatch');
  const realUnits=members.filter(i=>[...classes.keys()].every(p=>(n+BigInt(i))%BigInt(p)!==0n));
  if(realUnits.join(',')!==units.join(','))throw Error('CRT error');
  return {protected_sites:marks,ordinary_first_unit:String(n+BigInt(A)),primorial:String(step),classes:[...classes].sort((a,b)=>a[0]-b[0]),spare_primes:available.length};
}
function audit(cut,x,k) {
  const small=oldPrimes.filter(p=>p<=cut), large=oldPrimes.filter(p=>p>cut), fresh=primes(x).filter(p=>p>old);
  const candidates=members.filter(a=>small.every(p=>a%p!==residue(p)));
  const anchors=candidates.filter(a=>a<=length-arm);
  const weight=Object.fromEntries(candidates.map(a=>[a,large.filter(p=>a%p===residue(p)).reduce((s,p)=>s+candidates.filter(d=>d%p===residue(p)).length,0)]));
  const rows=[];let example=null;
  for(const a of anchors){
    const sites=candidates.filter(t=>a<t&&t<=a+arm),M=sites.length;
    let n=0,good=0,totalCost=0;
    for(const S of subsets(sites,k)){
      n++;const cost=S.reduce((v,t)=>v+weight[t],0);totalCost+=cost;
      if(weight[a]+cost+(k+1)+2>fresh.length)continue;
      good++;if(example===null)example=certify(cut,candidates,[a,...S],fresh);
    }
    if(n!==choose(M,k)||totalCost!==choose(M-1,k-1)*sites.reduce((v,t)=>v+weight[t],0))throw Error('binomial mass');
    rows.push({anchor:a,possible:n,certified:good,offset_mass:totalCost});
  }
  return {cut,x,k,anchors:rows.length,possible:rows.reduce((v,r)=>v+r.possible,0),certified:rows.reduce((v,r)=>v+r.certified,0),fully_certified_phases:rows.filter(r=>r.possible>0&&r.certified===r.possible).length,rows,example};
}
const reports=[];
for(const cut of [13,19,31,47]) for(const x of [113,149,223]) for(const k of [2,3,4]) reports.push(audit(cut,x,k));
const result={method:'Exact 73# old covering window, anchored subset-cost test and ordinary CRT replay',old,length,arm,old_cover_start:String(start),unit_convention:'site i survives a phase b_p if and only if i mod p differs from b_p; an ordinary witness index is n+i',reports};
console.log(JSON.stringify(result,null,2));
