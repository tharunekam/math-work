import {readFileSync} from 'node:fs';

function transfer(prior,p,checkDirect) {
  const prime=n=>Number.isSafeInteger(n)&&n>=2&&!Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,j)=>j+2).some(d=>n%d===0);
  if(!prime(p)||p===2||!prior.includes(2)||prior.includes(p)||new Set(prior).size!==prior.length||!prior.every(prime)) throw Error('requires a distinct odd new prime and a squarefree even old wheel');
  const P=prior.reduce((x,q)=>x*q,1);
  const old=new Map(), merged=new Map(), runs=new Map();
  const bump=(h,x,k=1)=>h.set(x,(h.get(x)||0)+k);
  let previous=-1, left=-1, first=-1, color=p-1, size=1;
  function add(n) {
    const c=(n%p+p)%p, d=n-previous;
    if(previous>=1 && previous<=P) bump(old,d);
    if(c!==color) {
      if(first>=1 && first<=P) {
        bump(merged,n-left);
        bump(runs,size);
      }
      left=previous; first=n; color=c; size=1;
    } else size++;
    previous=n;
  }
  function visit(lo,hi,primes,fn) {
    const seg=262144;
    const bits=new Uint8Array(seg);
    for(let L=lo;L<=hi;L+=seg) {
      const R=Math.min(hi,L+seg-1), n=R-L+1;
      bits.fill(0,0,n);
      for(const q of primes) for(let i=(q-L%q)%q;i<n;i+=q) bits[i]=1;
      for(let i=0;i<n;i++) if(!bits[i]) fn(L+i);
    }
  }
  visit(1,P+1,prior,add);
  const histogram=new Map();
  for(const [d,n] of old) bump(histogram,d,n*(p-2+(d%p===0?1:0)));
  for(const [d,n] of merged) bump(histogram,d,n);
  const expected=prior.reduce((x,q)=>x*(q-1),p-1);
  let count=0,length=0;
  for(const [d,n] of histogram) { if(!n) continue;count+=n;length+=n*d; }
  if(count!==expected||length!==p*P) throw Error('cyclic histogram invariants');
  if(checkDirect) {
    const direct=new Map();
    let prev=1;
    visit(2,p*P+1,[...prior,p],n=>{bump(direct,n-prev);prev=n;});
    for(const d of new Set([...direct.keys(),...histogram.keys()]))
      if((direct.get(d)||0)!==(histogram.get(d)||0)) throw Error('direct distribution differs');
  }
  function table(h) { return Object.fromEntries([...h].filter(([,n])=>n).sort(([x],[y])=>x-y)); }
  const top=Math.max(...[...histogram.keys()].filter(d=>histogram.get(d)));
  return {old_primes:prior,p,old_period:P,new_period:p*P,reduced_residues:count,maximum_gap:top,
    maximum_multiplicity:histogram.get(top),old_gap_histogram:table(old),
    deleted_run_sizes:table(runs),merged_gap_histogram:table(merged),
    full_gap_histogram:table(histogram),compared_to_full_new_wheel:checkDirect};
}

function localRegression() {
  const primes=[2,3,5,7,11,13], G=[1,2,4,6,10,14];
  let tests=0, conflicts=0, compact=0, compactTests=0, maxDistance=0;
  for(let i=0;i<primes.length;i++) {
    const p=primes[i], a=[];
    function go(k) {
      if(k<i) {for(let r=0;r<primes[k];r++){a[k]=r;go(k+1);}return;}
      for(let y=0;y<=24;y++) {
        const S=[];
        for(let n=1;n<=y;n++) if(primes.slice(0,i).every((q,j)=>n%q!==a[j])) S.push(n);
        let diff=Infinity;
        for(let h=1;h<S.length;h++)
          if((S[h]-S[h-1])%p!==0) diff=Math.min(diff,S[h]-S[h-1]);
        const exists=Array.from({length:p},(_,r)=>r).some(r=>S.every(n=>n%p===r));
        if(exists===(diff<=G[i])) throw Error('local gap criterion');
        if(diff<Infinity) {conflicts++;maxDistance=Math.max(maxDistance,diff);}
        if(i>0 && G[i]<2*p) {
          compactTests++;
          if(exists!==(S.length<=1)) throw Error('one remaining site criterion');
          compact+=Number(exists);
        }
        tests++;
      }
    }
    go(0);
  }
  return {tests,nearby_conflicts:conflicts,longest_needed_split:maxDistance,
    tests_under_even_gap_condition:compactTests,extendible_with_at_most_one_survivor:compact};
}

function splitShapes(input) {
  const shapes={}, final_residues={}, removed={};
  for(const a of input.assignments) {
    const sites=Array.from({length:input.length+2},(_,n)=>n).filter(n=>
      input.primes.slice(0,-1).every((p,j)=>n%p!==a[j]));
    if(sites[0]!==0||sites.at(-1)!==input.length+1) throw Error('an old endpoint was lost');
    for(const n of sites.slice(1,-1)) if(n%input.cutoff!==a.at(-1)) throw Error('unremoved site');
    const key=sites.slice(1).map((n,i)=>n-sites[i]).join('+');
    shapes[key]=(shapes[key]||0)+1;
    final_residues[a.at(-1)]=(final_residues[a.at(-1)]||0)+1;
    removed[sites.length-2]=(removed[sites.length-2]||0)+1;
  }
  return {shapes,final_residues,removed};
}

const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67];
const ordered=primes.slice(1,10).map((p,i)=>transfer(primes.slice(0,i+1),p,p<=23));
const mixed=[[[2,5,7,11,13],3],[[2,3,7,11,13,17],5],[[2,3,5,11,13,17,19],7]].map(([old,p])=>transfer(old,p,true));
function read(cutoff,length) {
  const s=readFileSync(new URL('../finite-next/all-vectors-'+cutoff+'.txt',import.meta.url),'utf8');
  return {cutoff,length,primes:primes.filter(q=>q<=cutoff),assignments:s.trim().split('\n').map(l=>l.trim().split(/\s+/).map(Number))};
}
const output={ordered,mixed,local_regression:localRegression(),merged_maxima:{61:splitShapes(read(61,131)),67:splitShapes(read(67,151))}};
console.log(JSON.stringify(output,null,2));
