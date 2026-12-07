// Original cyclic differences and integer capacities. No graph library.
import assert from 'node:assert/strict';
const equal=(a,b)=>assert.equal(a,b);
const plus=(a,b)=>a+b;
let seed=113941, hosts=0, rows=0, seamTests=0, prefixTests=0, twoPivots=0, nonsurjective=0, heavy=0;
function rand(n) {seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);}
function cycle(k,x,y) {const q=Math.abs(x-y), d=Math.min(q,6*k-q);return k<=d && d<2*k;}
function generate() {
  const cols=[];
  function full(m) {cols.push(Array.from({length:6},(_,a)=>m[a%3]/2));}
  function singleton(h,w) {const a=Array(6).fill(0);a[h+3*rand(2)]=w;cols.push(a);}
  for(let groups=1+rand(5),g=0;g<groups;g++) {
    if(rand(3)===0) {const b=2+2*rand(25);full([b,b,b]);continue;}
    const h=rand(3);let x=2+2*rand(12);singleton(h,x);
    function reflect() {
      const b=2+2*rand(22)+2*Math.max(0,x),m=[b,b,b];m[h]-=2*x;
      assert(m.every(v=>v>0 && v%2===0));full(m);x=-x;
    }
    for(let cnt=1+rand(4),i=0;i<cnt;i++) {
      reflect();
      if(rand(2) && i<cnt-1) {const w=2+2*rand(12);singleton(h,w);x+=w;}
    }
    if(x>0) reflect();
    if(x<0) singleton(h,-x);
  }
  return cols;
}

function check(cols) {
  const k=cols.length, sites=[], tot=cols.flat().reduce(plus), V=[0,0,0], data=[];
  for(let r=0;r<k;r++) for(let a=0;a<6;a++) if(cols[r][a]) {
    const z={x:a*k+r,phase:a%3,w:cols[r][a],r};sites.push(z);V[z.phase]+=z.w;
  }
  for(const w of V) equal(3*w,tot);
  for(const i of sites) {
    const neigh=sites.filter(j=>cycle(k,i.x,j.x));
    equal(3*neigh.reduce((s,j)=>s+j.w,0),tot);
    i.g=neigh.filter(j=>j.phase===(i.phase+2)%3).reduce((s,j)=>s+j.w,0);
    rows++;
  }
  if(cols.some(c=>c.some(w=>w===0))) nonsurjective++;
  const fullMass=cols.filter(a=>a.every(w=>w>0)).map(a=>a.reduce(plus));
  const mu=Math.max(...fullMass,0); if(2*mu>=tot) heavy++;
  const L=[0,0,0], E=[0,0,0], cuts=[null,null,null], costs=[0,0,0], target=tot/6;
  const potentials=()=>L.map((v,j)=>L[(j+1)%3]===L[(j+2)%3]?-((v-L[(j+1)%3])**2):0);
  for(let r=0;r<k;r++) {
    const m=Array.from({length:3},(_,i)=>cols[r][i]+cols[r][i+3]);
    const full=cols[r].every(w=>w>0),pot=potentials();
    for(let j=0;j<3;j++) equal(2*E[j],L[j]**2+pot[j]);
    if(full) {
      const centers=L.map((x,i)=>2*x+m[i]);equal(centers[0],centers[1]);equal(centers[0],centers[2]);
    }
    for(let j=0;j<3;j++) {
      if(!m[j]) continue;
      const g=sites.find(z=>z.r===r && z.phase===j).g;
      for(const z of sites.filter(z=>z.r===r && z.phase===j)) equal(z.g,g);
      if(full) equal(2*g,2*L[j]+m[j]);
      for(const y of [0,m[j]/2,m[j]]) {
        const X=L[j]+y;
        const diff=2*(E[j]+g*y)-X**2;
        if(full) equal(diff,pot[j]+y*(m[j]-y));
        else equal(diff,-((X-g)**2));
        prefixTests++;
      }
      const take=Math.max(0,Math.min(m[j],target-L[j]));
      costs[j]+=g*take;
      if(full && 0<take && take<m[j]) cuts[j]=r;
      E[j]+=g*m[j];
    }
    for(let i=0;i<3;i++) L[i]+=m[i];
  }
  equal(Math.max(...L),tot/3);
  const unique=new Set(cuts.filter(c=>c!==null));
  assert(unique.size<=2);
  if(cuts.every(c=>c!==null) && unique.size===2) twoPivots++;
  const best=Math.min(...costs);
  assert(144*best<=2*tot**2+3*mu**2);
  // Explicitly lift the three selected halves and score the actual quotient edges.
  for(let j=0;j<3;j++) {
    let rem=target;
    const select=sites.map(z=>{
      if(z.phase===(j+2)%3) return z.w;
      if(z.phase!==j) return 0;
      const take=Math.min(rem,z.w);rem-=take;return take;
    });
    equal(2*select.reduce(plus),tot);
    let physical=0;
    for(let a=0;a<sites.length;a++) for(let b=0;b<a;b++)
      if(cycle(k,sites[a].x,sites[b].x)) physical+=select[a]*select[b];
    equal(physical,costs[j]);
  }
  // Re-cut from every translated original column and locate an actual balanced seam.
  const boundary=cols.map((_,r)=>{
    const Vnew=[0,0,0];
    for(const q of sites) {
      const t=(q.x-r+6*k)%(6*k);
      Vnew[Math.floor(t/k)%3]+=q.w;
    }
    return Vnew;
  });
  for(let r=0;r<k;r++) {
    const balanced=Array.from({length:k},(_,i)=>boundary[(i+r)%k]).some(v=>v.every(x=>3*x===tot));
    assert(balanced);seamTests++;
  }
  if(2*mu<=tot) {
    const independent=boundary.some(v=>v.some(n=>100*n>41*tot));
    if(!independent) assert(20000*best<=369*tot**2);
  }
  hosts++;
}
for(let i=0;i<900;i++) check(generate());
assert(twoPivots>0 && nonsurjective>0 && heavy>0);
console.log(JSON.stringify({hosts,rows,seamTests,prefixTests,twoPivots,nonsurjective,heavy}));
