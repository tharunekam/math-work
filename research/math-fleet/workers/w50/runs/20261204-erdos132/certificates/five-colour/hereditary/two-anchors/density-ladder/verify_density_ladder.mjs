// Exact finite cyclic-group cross-check for Kneser's coset count, sharp density
// cutoffs, full angular/chord support, and the simultaneous defect bound.
export function verify(limit=22) {
  if (!Number.isInteger(limit) || limit<3 || limit>27) throw Error('grid outside exact 32-bit range');
  function count(mask) { let r=0; for (;mask;mask&=mask-1) ++r; return r; }
  let examined=0, critical=0, densityChecks=0, jointChecks=0;
  const histogram={}, exactTwo=[], leastOutside={};
  for (let N=3;N<=limit;N++) {
    const all=2**N-1;
    const shift=(x,i)=>((x<<i)&all)|(x>>>(N-i));
    const differenceMask=x=>{
      let q=1;
      for(let i=1;2*i<=N;i++) if(x&shift(x,i)) q|=(1<<i)|(1<<(N-i));
      return q;
    };
    const stability=new Map;
    for(let X=1;X<=all;X+=2) {
      examined++;
      const Q=differenceMask(X), h=count(X), q=count(Q);
      if (2*h<=q) continue;
      critical++;
      let step=stability.get(Q);
      if(step===undefined) {
        step=1; while(step<N && shift(Q,step)!==Q) step++;
        stability.set(Q,step);
      }
      if(N%step!==0)throw Error('period does not divide order');
      const m=N/step;
      let filled=0;for(let z=0;z<N;z+=step) filled |= z===0 ? X : shift(X,z);
      const slots=count(filled), a=slots/m;
      if(!Number.isInteger(a)||q!==(2*a-1)*m||differenceMask(filled)!==Q) throw Error('critical structure');
      histogram[a]=(histogram[a]||0)+1;
      if(a===2 && exactTwo.length<10 && (slots-h)>0) exactTwo.push({N,X,q,m,a,h});
      for(let k=1;k<=Math.min(a+2,12);k++) {
        for (let n=q;(k+1)*n<(2*k+1)*h;n++) {
          densityChecks++;
          if(a>k)throw Error('too many phases');
          if(a===k) {
            jointChecks++;
            if((k+1)*(n-q)+(2*k+1)*(a*m-h)>=m) throw Error('joint defect');
          }
        }
      }
      if (a>1 && !(a in leastOutside)) leastOutside[a]={N,X,a,h,q,m};
    }
  }
  const sharp=[];
  for(let a=2;a<=24;a++) {
    const period=2*a+1,m=7,N=period*m;
    const X=new Set;for(let u=0;u<m;u++) for(let i=0;i<a;i++)X.add(u*period+i);
    const Q=new Set;for(const x of X)for(const y of X)Q.add((N+x-y)%N);
    if(Q.size!==(2*a-1)*m || X.size!==a*m)throw Error('progression extremizer');
    sharp.push({a,m,q:Q.size,h:X.size});
  }
  return {grids_through:limit,input_sets:examined,small_quotient_sets:critical,phase_histogram:histogram,
    strict_cutoff_checks:densityChecks,endpoint_defect_checks:jointChecks,examples:exactTwo,first_phases:leastOutside,
    sharp_coset_progressions:sharp};
}
if(typeof process!=='undefined' && process.argv[1]?.endsWith('verify_density_ladder.mjs'))console.log(JSON.stringify(verify(),null,2));
