import {readFileSync} from 'node:fs';

function validate(a61,a67) {
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  function matching(S,F) {
    const options=F.map(p=>{
      const e=[];
      for(let i=0;i<S.length;i++) for(let j=i+1;j<S.length;j++)
        if((S[j]-S[i])%p===0) e.push((1<<i)|(1<<j));
      return e;
    }).filter(e=>e.length);
    const cache=new Map();
    function rec(k,used) {
      if(k===options.length) return 0;
      const key=k+','+used;
      if(cache.has(key)) return cache.get(key);
      let best=rec(k+1,used);
      for(const e of options[k]) if(!(e&used)) best=Math.max(best,1+rec(k+1,used|e));
      cache.set(key,best); return best;
    }
    return rec(0,0);
  }
  const results=[];
  for(const A of [a61,a67]) {
    let tests=0, tight=0, nonempty=0, positiveMatching=0, nontrivial=0;
    let maxS=0;
    for(const a of A.assignments) for(const z of [19,23,29,31,37,43,47,53]) {
      const F=A.primes.filter(p=>p>z);
      for(const [L,H] of [[1,A.length],[2,A.length-1],[7,A.length-11]]) {
        const rem=[];
        for(let i=L;i<=H;i++) if(A.primes.every((p,j)=>p>z||i%p!==a[j])) rem.push(i);
        for(const M of [2,3,4,5,6,7,8,10,12,16]) {
          if(F.some(p=>gcd(M,p)!==1||H-L>=2*M*p)) continue;
          for(let c=0;c<M;c++) {
            const S=rem.filter(n=>n%M===c);
            if(S.length>=31) throw Error('mask capacity');
            for(const p of F) {
              const n=new Map();
              for(const s of S) { const r=s%p; n.set(r,(n.get(r)||0)+1); }
              if([...n.values()].some(k=>k>2)) throw Error('three sites on a row');
            }
            const nu=matching(S,F);
            if(S.length>F.length+nu) throw Error('violates matching bound');
            tests++; tight+=Number(S.length===F.length+nu); nonempty+=Number(S.length>0);
            positiveMatching+=Number(nu>0); nontrivial+=Number(S.length>F.length); maxS=Math.max(maxS,S.length);
          }
        }
      }
    }
    results.push({cutoff:A.cutoff,complete_cover_assignments:A.assignments.length,tests,tight,nonempty,positive_matching:positiveMatching,requires_a_matching:nontrivial,max_sites:maxS});
  }
  return results;
}

function testSingle() {
  const primes=[2,3,5,7,11,13];
  const results=[];
  for(let i=0;i<primes.length;i++) {
    const p=primes[i], early=primes.slice(0,i), a=[];
    let tests=0, split=0, extendible=0, empty=0;
    function at(k) {
      if(k<early.length) { for(let j=0;j<early[k];j++) {a[k]=j;at(k+1);} return; }
      for(let y=0;y<=24;y++) {
        const S=Array.from({length:y},(_,j)=>j+1).filter(n=>early.every((q,h)=>n%q!==a[h]));
        let extend=false;
        for(let r=0;r<p;r++) if(S.every(n=>n%p===r)) extend=true;
        const witness=S.some(u=>S.some(v=>u%p!==v%p));
        if(extend===witness) throw Error('wrong single-prime criterion');
        tests++; split+=Number(witness); extendible+=Number(extend); empty+=Number(!S.length);
      }
    }
    at(0); results.push({last_prime:p,tests,split_pairs:split,extendible,empty});
  }
  return results;
}

const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67];
function full(cutoff,length) {
  const path=new URL('../finite-next/all-vectors-'+cutoff+'.txt',import.meta.url);
  const assignments=readFileSync(path,'utf8').trim().split('\n').map(l=>l.trim().split(/\s+/).map(Number));
  return {cutoff,length,primes:primes.filter(p=>p<=cutoff),assignments};
}
const result={progression_bounds:validate(full(61,131),full(67,151)),single_reserve:testSingle()};
console.log(JSON.stringify(result,null,2));
