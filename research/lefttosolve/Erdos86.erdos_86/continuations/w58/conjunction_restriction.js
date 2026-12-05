"use strict";

// node conjunction_restriction.js
// A fixed assignment is enumerated once per face. Literal signs and free sets are exhaustive.
function termSurvivalReplay() {
  function pop(x){let w=0;while(x){x&=x-1;w++;}return w;}
  function choose(n,k){if(k<0||k>n)return 0;let b=1;for(let j=1;j<=k;j++)b=b*(n-j+1)/j;return b;}
  function fixedCount(h0,m0,n,m,w,u,j){
    const sets=choose(u,j)*choose(h0-u,m0-j);
    return sets ? sets*2**(n-m-w+j) : 0;
  }
  const levels=[];
  for(let h=1;h<=6;h++) {
    const summary={high_axes:h,terms:0,term_face_assignments:0,residual_counts:0,
      marked_row_counts:0,tail_bounds:0,unbiased_mass_tests:0};
    for(let b=0;b<=2;b++) {
      const n=h+b,N=1<<n,H=(1<<h)-1,tag=1<<(h-1);
      const faces=[];
      for(let S=0;S<=H;S++) {
        const m=pop(S), fixed=(N-1)^S;
        for(let x=fixed;;x=(x-1)&fixed) {
          faces.push([S,x,m]);
          if(x===0)break;
        }
      }
      for(let T=0;T<N;T++) {
        const w=pop(T),u=pop(T&H);
        for(let positive=T;;positive=(positive-1)&T) {
          const counts=Array.from({length:h+1},()=>new Int32Array(h+1));
          const marked=Array.from({length:h+1},()=>new Int32Array(h+1));
          for(const [S,x,m] of faces) {
            const fixed=T & ~S;
            if((fixed & (x^positive))===0) {
              const j=pop(S&T);counts[m][j]++;
              if(S&tag)marked[m][j]++;
            }
          }
          for(let m=0;m<=h;m++) {
            let mass=0,tail=0,upper=0;
            for(let j=m;j>=0;j--) {
              const actual=counts[m][j];
              const expected=fixedCount(h,m,n,m,w,u,j);
              if(actual!==expected)throw Error("unconditional hypergeometric count");
              summary.residual_counts++;mass+=actual*2**(m-j);
              if(m>0 && !(T&tag)) {
                const expectedMarked=fixedCount(h-1,m-1,n,m,w,u,j);
                if(marked[m][j]!==expectedMarked)throw Error("conditioned on marked row");
                summary.marked_row_counts++;
              }
              tail+=actual;
              upper+=choose(h-j,m-j)*choose(2*j,j)*2**(n-j);
              if(tail*2**m>upper)throw Error("uniform width tail");
              summary.tail_bounds++;
            }
            if(mass*2**w!==choose(h,m)*2**n)throw Error("unbiased mass of term");
            summary.unbiased_mass_tests++;
          }
          summary.terms++;summary.term_face_assignments+=faces.length;
          if(positive===0)break;
        }
      }
    }
    levels.push(summary);
  }
  return {arithmetic:"exact integer counts",outside_axes_per_case:[0,1,2],levels};
}

console.log(JSON.stringify(termSurvivalReplay(),null,2));
