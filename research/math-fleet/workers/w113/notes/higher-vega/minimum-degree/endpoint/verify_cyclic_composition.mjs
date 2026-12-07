import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

function verifyComposition() {
  const require = (condition,message)=>{if(!condition)throw Error(message);};
  let graphCases=0, intermediateCases=0, smallLowerCases=0, branches=0, feasiblePivots=0, algebraCases=0, exteriorAllocations=0;
  const memo=new Map();
  function trueHalf(columns) {
    const tag=columns.join(',');if(memo.has(tag))return memo.get(tag);
    const k=columns.length,n=6*k,W=6*columns.reduce((a,b)=>a+b,0),half=W/2;
    const w=Array.from({length:n},(_,i)=>columns[i%k]);
    const adjacent=w.map((_,i)=>w.map((_,j)=>{const d=Math.min(Math.abs(i-j),n-Math.abs(i-j));return k<=d&&d<2*k;}));
    for(let i=0;i<n;i++)require(adjacent[i].reduce((s,a,j)=>s+(a?w[j]:0),0)===W/3,'physical regularity');
    const degree=Array(n).fill(0),selected=Array(n).fill(false);
    let best=Infinity,winning;
    function visit(i,mass,cost) {
      branches++;
      if(mass>half||cost>=best)return;
      if(i===n) {
        for(let j=0;j<n;j++)if(!selected[j]&&mass+w[j]>=half) {
          feasiblePivots++;
          const E=cost+(half-mass)*degree[j];
          if(E<best){best=E;winning=[selected.map((b,i)=>b?i:null).filter(j=>j!==null),j,half-mass];}
        }
        return;
      }
      visit(i+1,mass,cost);
      if(mass+w[i]>half || cost+w[i]*degree[i]>=best)return;
      selected[i]=true;
      for(let j=0;j<n;j++)if(adjacent[i][j])degree[j]+=w[i];
      visit(i+1,mass+w[i],cost+w[i]*degree[i]);
      for(let j=0;j<n;j++)if(adjacent[i][j])degree[j]-=w[i];
      selected[i]=false;
    }
    visit(0,0,0);
    const y=Array(n).fill(0);
    for(const i of winning[0])y[i]=w[i];y[winning[1]]+=winning[2];
    let E=0;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(adjacent[i][j])E+=y[i]*y[j];
    require(E===best&&y.every((v,i)=>0<=v&&v<=w[i])&&y.reduce((s,v)=>s+v,0)===half,'optimal witness');
    const result={edge_mass:best,total_mass:W,full_sites:winning[0],pivot:winning[1],pivot_mass:winning[2]};
    memo.set(tag,result);return result;
  }
  const samples=[];
  for(const b of [1,2,4,7])for(const delta of [0,1,3,8])samples.push([2*b+delta,b]);
  for(const [b,c] of [[1,1],[2,1],[3,1],[4,1],[3,2],[4,3],[7,4]])
    for(const delta of [0,1,3,7]) {
      const a=2*(b+c)+delta;
      samples.push([a,b,c],[b,a,c]);
    }
  for(const [b,c] of [[1,1],[2,1],[4,1],[3,2],[4,3],[7,4]]) {
    for(let a=b+c;a<2*(b+c);a++)samples.push([a,b,c]);
  }
  samples.push([27,9,3,1],[18,5,3,1]);
  for(const columns of samples){
    const a=Math.max(...columns),i=columns.indexOf(a);
    const suffix=[...columns.slice(i+1),...columns.slice(0,i)];
    const B=suffix.reduce((a,b)=>a+b,0),s=trueHalf(suffix);
    require(a>=B,'test domain');if(a<2*B)intermediateCases++;
    const predicted=Math.min(a*(a+B),3*a*B+s.edge_mass);
    require(trueHalf(columns).edge_mass===predicted,'exact original composition '+columns);
    graphCases++;
  }
  for(const row of [[4,3,2],[3,3,2],[2,2,2],[4,3,3],[8,5,4],[7,6,4],[5,4,3,2]]) {
    const original=trueHalf(row), largest=Math.max(...row),S=row.reduce((a,b)=>a+b,0);
    require(2*largest<S&&original.edge_mass>=largest*S,'lower for sub-half columns');
    smallLowerCases++;
  }
  let triple=trueHalf([7,2,1]);
  require(triple.edge_mass===69&&triple.total_mass===60,'concrete 60-vertex lower');
  // All chosen light class masses and excess costs here are unnormalized integers.
  for(let a=1;a<=12;a++)for(let r=2;r<=2*a;r+=2)for(let s=0;s<=a;s++)for(let z=0;z<=a;z++){
    const x=2*a-s,y=a-z,L=3*r/2+s+z;
    if(L>3*r)continue;
    algebraCases++;
    const cross=y*(L-r)+(x-y)*Math.max(0,L-2*r);
    const lower=(a-s)*(a-z)+cross+r*(s+z),difference=lower-a*(a+r/2);
    require(difference===r*s+r*z/2-z*z+(a-s+z)*Math.max(0,s+z-r/2)&&difference>=0,'piecewise polynomial identity');
    for(let A=0;A<=r;A++)for(let B=0;B<=r;B++){
      const C=L-A-B;if(C<0||C>r)continue;
      for(let y1=0;y1<=y;y1++){
        require(x*A+y1*B+(y-y1)*C>=cross,'three-part exterior rearrangement');
        exteriorAllocations++;
      }
    }
  }
  const scale=10n**15n;
  function interval(g) {
    let lo=0n,hi=scale;
    while(hi-lo>1n) {
      const p=(lo+hi)/2n,q=scale-p;
      const sign=3n*p*q*scale+g*q*q-p*scale*scale;
      if(sign>=0n)lo=p;else hi=p;
    }
    return [lo,hi];
  }
  let I=[0n,0n];const sharpIndices=[];
  for(let k=2;k<=12;k++){
    I=[interval(I[0])[0],interval(I[1])[1]];
    sharpIndices.push({index:k,heavy_interval:I.map(String)});
  }
  return {comparison:'unordered original-edge counts',direct_compositions:graphCases,half_to_two_thirds_cases:intermediateCases,small_column_lower_cases:smallLowerCases,distinct_exact_graph_minima:memo.size,
          branch_states:branches,feasible_pivots_examined:feasiblePivots,exceptional_algebra_cases:algebraCases,
          exterior_allocations:exteriorAllocations,sixty_vertex_example:triple,interval_denominator:String(scale),
          sharp_indices:sharpIndices,all_index_supremum:'(5-sqrt(13))/72'};
}
const checked=verifyComposition();
checked.source_sha256=createHash('sha256').update(readFileSync(new URL(import.meta.url))).digest('hex');
console.log(JSON.stringify(checked));
