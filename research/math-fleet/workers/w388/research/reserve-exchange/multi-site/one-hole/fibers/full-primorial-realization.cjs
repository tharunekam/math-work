'use strict';

function primesThrough(bound) {
  const composite=new Uint8Array(bound+1), answer=[];
  for(let p=2;p<=bound;p++) if(!composite[p]){
    answer.push(p);
    for(let j=p*p;j<=bound;j+=p)composite[j]=1;
  }
  return answer;
}
function setup(parts,r,labels,protectEnds=false) {
  const k=parts.reduce((a,b)=>a+b,0), rows=labels.slice(0,k), aux=labels.slice(k);
  const marks=rows.map(p=>p*aux[0]);
  let start=0;
  for(const size of parts){
    for(let i=start;i<start+size;i++) for(let j=start;j<i;j++) marks.push(rows[i]*rows[j]);
    start+=size;
  }
  let left=r;
  if(protectEnds) {
    marks.push(aux[0]*aux[1],aux.at(-2)*aux.at(-1));
    left-=2;
  }
  for(let i=0;i<aux.length;i++)for(let j=0;j<i&&left;j++) {
    const mark=aux[i]*aux[j];
    if(!marks.includes(mark)){marks.push(mark);left--;}
  }
  if(left || new Set(marks).size!==marks.length)throw Error('distinct marks');
  marks.sort((a,b)=>a-b);
  const lo=marks[0],hi=marks.at(-1),length=hi-lo+1;
  const ordered=rows.slice().sort((a,b)=>a-b);
  if(length>ordered[0]*ordered[1])return null;
  for(const p of rows){
    const nz=marks.map(x=>x%p).filter(x=>x!==0);
    if(new Set(nz).size!==nz.length)return null;
  }
  return {k,parts,r,labels,rows,marks,lo,hi,length};
}
function findLabels(parts,r) {
  const k=parts.reduce((a,b)=>a+b,0);
  let aux=2;while(aux*(aux-1)/2<r)aux++;
  const primes=primesThrough(10000);
  let best=null;
  for(let left=4;left+k+aux<primes.length;left++){
    const labels=primes.slice(left,left+k+aux);
    for(let j=0;j<Math.min(12,labels.length);j++) {
      const v=setup(parts,r,labels.slice(j).concat(labels.slice(0,j)));
      if(v&&(!best||v.length<best.length))best=v;
    }
    if(best&&primes[left]>3*Math.max(...best.rows))break;
  }
  if(!best)throw Error('no cluster');
  return best;
}
function holdRows(v) {
  const active=new Set(v.rows),marks=new Set(v.marks),removed=new Uint8Array(v.length);
  const primes=primesThrough(Math.max(12000,4*v.length)),fixed=[];
  const low=Math.min(...v.labels);
  for(const p of primes){
    if(p>=low)break;
    if(v.marks.some(n=>n%p===0))throw Error('small divisor of a mark');
    for(let n=v.lo+(p-v.lo%p)%p;n<=v.hi;n+=p)removed[n-v.lo]=1;
    fixed.push([p,0]);
  }
  let stock=[];
  for(let n=v.lo;n<=v.hi;n++)if(!removed[n-v.lo]&&!marks.has(n))stock.push(n);
  const before=stock.length,largest=Math.max(...v.rows);
  let top=0;
  for(const p of primes){
    if(p<low)continue;
    if(!active.has(p)){
      const forbidden=new Set(v.marks.map(n=>n%p)),hits=new Map();
      for(const n of stock){
        const a=n%p;
        if(!forbidden.has(a))hits.set(a,(hits.get(a)||0)+1);
      }
      let a=0,h=0;
      while(forbidden.has(a))a++;
      if(a>=p)throw Error('no unused residue');
      for(const [res,num] of hits)if(num>h||(num===h&&res<a)){a=res;h=num;}
      fixed.push([p,a]); stock=stock.filter(n=>n%p!==a);
    }
    top=p;
    if(!stock.length&&p>=largest)break;
  }
  if(stock.length)throw Error('reserve exhausted');
  const count=new Uint16Array(v.length);
  for(const [p,a] of fixed)
    for(let n=v.lo+((a-v.lo)%p+p)%p;n<=v.hi;n+=p)count[n-v.lo]++;
  const actual=[];
  for(let n=v.lo;n<=v.hi;n++)if(!count[n-v.lo])actual.push(n);
  if(JSON.stringify(actual)!==JSON.stringify(v.marks))throw Error('interval discrepancy');
  const full=primesThrough(top);
  if(fixed.length+active.size!==full.length||full.some((p,i)=>!active.has(p)&&!fixed.some(([q])=>q===p)))throw Error('missing row');
  return {top,before,fixed};
}
function directMultiplicity(v) {
  // All future hit options are enumerated from the actual residues of surviving integers.
  const k=v.rows.length, stocks=v.rows.map(p=>v.marks.map(n=>n%p));
  let total=0n, feasibleSupports=0;
  for(let mask=0;mask<2**k;mask++){
    const moving=[], held=[];
    for(let i=0;i<k;i++)((mask>>i)&1?moving:held).push(i);
    const residual=v.marks.map((_,j)=>j).filter(j=>held.every(i=>stocks[i][j]!==0));
    const target=residual.length-v.r;
    if(target<moving.length)throw Error('designated classes lost fewer than their private sites');
    if(target>moving.length)continue;
    feasibleSupports++;
    function place(i,used){
      if(i===moving.length)return 1n;
      const row=moving[i],seen=new Set(); let sum=0n;
      for(const j of residual){
        const a=stocks[row][j];
        if(a===0)continue;
        if(seen.has(a))throw Error('nonzero residue hit twice');
        seen.add(a);
        if(used.has(j))continue;
        used.add(j);sum+=place(i+1,used);used.delete(j);
      }
      return sum;
    }
    total+=place(0,new Set());
  }
  return {feasibleSupports,total:total.toString()};
}
function witness(parts,r) {
  const s=findLabels(parts,r), cover=holdRows(s),count=directMultiplicity(s);
  return {...s,cutoff:cover.top,prepatch_unmarked_survivors:cover.before,
          fixed_rows:cover.fixed,multiplicity:count};
}

function anchored(parts) {
  const r=2, k=parts.reduce((a,b)=>a+b), pool=primesThrough(20000);let winner=null;
  for(let i=8;i+k+4<pool.length;i++){
    const batch=pool.slice(i,i+k+4), rows=batch.slice(2,k+2);
    const aux=[batch[0],batch[1],batch.at(-2),batch.at(-1)];
    // Cyclic label permutations keep the same two extremal isolated products.
    for(let shift=0;shift<k;shift++){
      const assigned=rows.slice(shift).concat(rows.slice(0,shift),aux);
      const v=setup(parts,r,assigned,true);
      if(v&&(!winner||v.length<winner.length))winner=v;
    }
    if(winner&&pool[i]>3*Math.max(...winner.rows))break;
  }
  if(!winner)throw Error('no anchored cluster');
  const fixed=holdRows(winner), survivors=winner.marks.filter(x=>winner.rows.every(p=>x%p!==0));
  if(JSON.stringify(survivors)!==JSON.stringify([winner.lo,winner.hi]))throw Error('endpoints');
  return {...winner,cutoff:fixed.top,fixed_rows:fixed.fixed,
    doubled_rank_sites:survivors,multiplicity:directMultiplicity(winner)};
}

function run() {
  return [witness([2,2,3],3),witness([2,2,2,3,3],5),anchored([2,2,3])];
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
