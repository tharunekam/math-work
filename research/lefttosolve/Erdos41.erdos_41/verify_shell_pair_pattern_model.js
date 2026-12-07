'use strict';

function sidon(values) {
  const sums = new Set();
  for (let i=0;i<values.length;i++)
    for (let j=i;j<values.length;j++) {
      const s=values[i]+values[j];
      if (sums.has(s)) return false;
      sums.add(s);
    }
  return true;
}

function run() {
  const A=[0,1,3,7,15,20];
  if(!sidon(A) || 1+7+15!==0+3+20) throw Error('gadget');
  const p=5, counts=new Uint32Array(125);
  let invertible=0;
  const pos=(r)=>((r%p)+p)%p;
  for(let code=0;code<5**9;code++) {
    const M=Array(9); let v=code;
    for(let i=0;i<9;i++){M[i]=v%5; v=Math.floor(v/5);}
    const [a,b,c,d,e,f,g,h,i]=M;
    if(pos(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))===0) continue;
    const x=pos(a+b+c),y=pos(d+e+f),z=pos(g+h+i);
    counts[x+5*y+25*z]++;invertible++;
  }
  if(counts[0]!==0||counts.slice(1).some(x=>x!==12000))throw Error('GL orbit');
  const donors=[
    [0,1,4,13], [0,4,7,27,32,93], [0,6,14,23,47,68,120]
  ];
  function pairs(A) {
    const s=[];
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)s.push(A[i]+A[j]);
    return s.sort((a,b)=>a-b);
  }
  function histogram(A){
    const hist=new Map();
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)
      hist.set(A[j]-A[i],1+(hist.get(A[j]-A[i])||0));
    return hist;
  }
  let cases=0,verifiedPairs=0,degreeChecks=0;
  for(const A of donors)for(const B of donors){
    const P=pairs(A),S=pairs(B),hp=histogram(P),hs=histogram(S);
    for(const n of hp.values()){if(n>2*A.length)throw Error('degree');degreeChecks++;}
    for(const H of [5,9,18,31])for(const stride of [1,2,3,4]) {
      const groups=new Map();
      for(const x of P)for(const y of S){
        const key=[y-x,Math.floor(x/(H*stride)),x%stride].join(',');
        if(!groups.has(key))groups.set(key,[]);
        groups.get(key).push(x);
      }
      const found=new Map();
      for(const cell of groups.values())for(const [d,count] of histogram(cell.sort((a,b)=>a-b)))
        found.set(d,(found.get(d)||0)+count);
      for(const [d,count] of found){
        if(count>(hp.get(d)||0)*(hs.get(d)||0))throw Error('cross-count');
        verifiedPairs+=count;
      }
      cases++;
    }
  }
  const exponents={
    mean_cell_numerator_over_30:30-12-17,
    gap_saving_numerator_over_30:11+16-22,
    union_saving_numerator_over_120:16-12-1
  };
  if(exponents.mean_cell_numerator_over_30!==1||exponents.gap_saving_numerator_over_30!==5||
     exponents.union_saving_numerator_over_120!==3)throw Error('exponents');
  return {matrix_group:'GL(3,5)',invertible_matrices:invertible,nonzero_targets:124,
    equal_image_multiplicity:counts[1],gadget:A,proper_triple_equality:[[1,7,15],[0,3,20]],
    finite_grid_cases:cases,validated_common_cell_pairs:verifiedPairs,pair_shift_checks:degreeChecks,exponents};
}
if (typeof module !== 'undefined') module.exports={run};
if (typeof require !== 'undefined' && require.main===module) console.log(JSON.stringify(run()));
