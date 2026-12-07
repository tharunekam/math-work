// Exact finite arithmetic regression, not a Lean checker receipt.
// Run: node cyclic-pool-groups-replay.js
function replayCyclicPools() {
  const range=n=>Array.from({length:n},(_,i)=>i);
  function comb(n,k){if(k<0||k>n)return [];if(k===0)return [[]];const out=[];function rec(start,x){if(x.length===k){out.push(x);return;}for(let i=start;i<=n-k+x.length;i++)rec(i+1,[...x,i]);}rec(0,[]);return out;}
  function choose(n,k){if(k<0||k>n)return 0;let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return Math.round(z);}
  function esym(w,k){let v=Array(k+1).fill(0);v[0]=1;for(const x of w)for(let i=k;i>=1;i--)v[i]+=x*v[i-1];return v[k];}
  function tuples(xs,h,fn,p=[]){if(!h){fn(p);return;}for(const x of xs)tuples(xs,h-1,fn,[...p,x]);}
  const report={parameter_cases:0,ordered_label_tuples:0,singleton_subset_checks:0,complete_assignment_checks:0,union_histogram_checks:0,rank_five_check:null,rank_six_check:null};
  function one(n,k,h,a,b,L){
    const r=h*a+b,p=r-a,q=k-a-1,H=Math.floor((n-1)/q),c=(n-1)%q;
    if(k<=r||n<r||L<a||h-1>c||(h-1)*(L-1)>q-c)return;
    const pool=(h-1)*L;
    const weights=[...Array(pool).fill(H),...Array(c-h+1).fill(H+1),...Array(q-c-(h-1)*(L-1)).fill(H)];
    if(weights.length!==q||weights.reduce((x,y)=>x+y,0)!==n-h)throw Error("weights");
    const outside=weights.flatMap((w,type)=>Array(w).fill(type));
    const labelSets=comb(L,a), singletonSets=comb(n-h,b);
    let total=0,brute=0;const hist=Array(L+1).fill(0);
    tuples(labelSets,h,A=>{
      const union=new Set(A.flat()),u=L-union.size;
      hist[u]++;report.ordered_label_tuples++;
      const safe=weights.map((w,type)=>type<pool&&union.has(type%L)?0:w);
      const formula=esym(safe,b);total+=formula;
      let physical=0;
      for(const T of singletonSets){
        report.singleton_subset_checks++;
        let valid=true;
        for(let i=0;i<h&&valid;i++){
          const types=T.map(z=>outside[z]);
          for(let j=0;j<h;j++)if(j!==i){const d=(j-i+h)%h;for(const l of A[j])types.push((d-1)*L+l);}
          valid=new Set(types).size===types.length;
        }
        if(valid)physical++;
      }
      if(formula!==physical)throw Error(JSON.stringify({n,k,h,a,b,L,A,formula,physical}));
      brute+=physical;
    });
    const P=esym([...Array(c).fill(H+1),...Array(q-c).fill(H)],p);
    tuples(range(L),h-1,choices=>{
      const w=weights.slice();for(let j=0;j<h-1;j++)w[j*L+choices[j]]++;
      if(esym(w,p)!==P)throw Error("single-repeat invariance");
      report.complete_assignment_checks++;
    });
    let ie=0;
    for(let u=0;u<=L;u++){
      let v=0;for(let j=0;j<=L-u;j++)v+=(-1)**j*choose(L-u,j)*choose(L-u-j,a)**h;
      v*=choose(L,u);
      if(v!==hist[u])throw Error("histogram");
      report.union_histogram_checks++;
      ie+=v*esym([...Array((h-1)*u).fill(H),...weights.slice(pool)],b);
    }
    if(total!==ie||total!==brute)throw Error("total");
    if(b===1){const numerator=choose(L,a)**h*((n-h-pool*H)*L**h+pool*H*(L-a)**h);if(total*L**h!==numerator)throw Error("b=1 formula");}
    report.parameter_cases++;
    if(n===8&&k===6&&h===2&&a===2&&b===1&&L===3)report.rank_five_check={S:total,ordinary:P};
    if(n===9&&k===8&&h===3&&a===2&&b===0&&L===2)report.rank_six_check={S:total,ordinary:P};
  }
  for(let h=2;h<=3;h++)for(let a=2;a<=3;a++)for(let b=0;b<=2;b++)for(let L=a;L<=4;L++)for(let n=h*a+b;n<=12;n++)for(let k=h*a+b+1;k<=13;k++)one(n,k,h,a,b,L);
  if(report.rank_five_check?.S!==6||report.rank_five_check?.ordinary!==12||report.rank_six_check?.S!==1)throw Error("example");
  return report;
}
console.log(JSON.stringify(replayCyclicPools(), null, 2));

/* Actual execution result:
{
  "parameter_cases": 582,
  "ordered_label_tuples": 7506,
  "singleton_subset_checks": 79825,
  "complete_assignment_checks": 2147,
  "union_histogram_checks": 2265,
  "rank_five_check": {
    "S": 6,
    "ordinary": 12
  },
  "rank_six_check": {
    "S": 1,
    "ordinary": 28
  }
}
*/
