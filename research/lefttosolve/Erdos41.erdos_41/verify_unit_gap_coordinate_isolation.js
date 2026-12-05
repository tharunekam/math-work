'use strict';
// Run with node verify_unit_gap_coordinate_isolation.js.
// The first entry stays zero. Alter one or two consecutive-gap lengths.
// One gap change shifts a suffix; two shift an intervening block by t and
// the final suffix by u. Strict ordering and all cubic rank deadlines bound
// both integer shift ranges exactly. Equal numbers of final-suffix entries
// have equal coefficients of u, so an internal collision survives every u.
// A surviving middle shift is followed by an exact full triple-sum audit.
// Expected receipt: [{"n":20,"one":8734,"first":45218,"survivingFirst":14,"second":449,"valid":0},{"n":21,"one":941,"first":24787,"survivingFirst":0,"second":0,"valid":0}]
const rows=[
  [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
  [0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358]
];
function audit(a){
  const n=a.length, counters={n,one:0,first:0,survivingFirst:0,second:0,valid:0};
  const max=n**3, partial=new Uint32Array(6*max+1), full=new Uint32Array(3*max+1);
  let ep=0,ef=0;
  const capacity=(start,end)=>Math.min(...a.slice(start,end).map((x,i)=>(i+start+1)**3-x));
  for(let i=1;i<n;++i){
    if(capacity(0,i)<0)continue;
    for(let j=i+1;j<=n;++j){
      const buckets=Array.from({length:4},()=>[]);
      for(let x=0;x<n;++x)for(let y=x;y<n;++y)for(let z=y;z<n;++z){
        const middle=[x,y,z].filter(k=>i<=k && k<j).length, last=[x,y,z].filter(k=>j<=k).length;
        buckets[last].push([a[x]+a[y]+a[z],middle]);
      }
      const lower=a[i-1]+1-a[i],upper=capacity(i,j),tailCap=j<n?capacity(j,n):0;
      const values=buckets.map(b=>new Int32Array(b.length));
      for(let t=lower;t<=upper;++t){
        if(t===0)continue;
        if(j===n)++counters.one;else ++counters.first;
        const lowTail=j<n?a[j-1]+t+1-a[j]:0;
        if(lowTail>tailCap)continue;
        let ok=true;
        for(let c=0;c<4 && ok;++c){
          ++ep;
          for(let k=0;k<buckets[c].length;++k){
            const [base,middle]=buckets[c][k],w=base+t*middle;
            if(partial[w]===ep){ok=false;break;}
            partial[w]=ep;values[c][k]=w;
          }
        }
        if(!ok)continue;
        if(j===n){++counters.valid;continue;}
        ++counters.survivingFirst;
        for(let u=lowTail;u<=tailCap;++u){
          if(u===t)continue;
          ++counters.second;++ef;let good=true;
          for(let c=0;c<4 && good;++c)for(const w of values[c]){
            const v=w+c*u;
            if(v<0 || v>3*max)throw Error('bounds');
            if(full[v]===ef){good=false;break;}
            full[v]=ef;
          }
          if(good)++counters.valid;
        }
      }
    }
  }
  return counters;
}
const receipt=rows.map(audit);
if(receipt.some(r=>r.valid!==0))throw Error('found a unit-cubic neighbor');
console.log(JSON.stringify(receipt));
