// All energies are unordered. Integral capacities and the requested mass share one denominator.
const SITES = [1,2,3,4,5,6,7,8,9,10,12,14];
const OUTSIDE = [1,6,2,7,12,14,9];
function physicalEdge(i,j) {
  if (i===j) return false;
  if (i>j) return physicalEdge(j,i);
  if (j<8) return j-i>=3 && j-i<=5;
  if (i<8) return j<14 && (j-8)%3===Math.floor(i/3);
  if (j<14) return j-i===1 || j-i===5;
  return i<14 ? (i-8)%2===j-14 : i===14 && j===15;
}
function integerEnergy(s,sites) {
  let cost=0;
  for(let i=0;i<sites.length;i++) for(let j=0;j<i;j++)
    if (physicalEdge(sites[i],sites[j])) cost+=s[sites[i]]*s[sites[j]];
  return cost;
}
function factorEnergy(s) {
  const [a,b,c,d,e]=[3,4,5,8,10].map(i=>s[i]);
  const [u,v,r,q,z]=[1,7,12,14,9].map(i=>s[i]);
  const g=u+s[2], h=v+s[6];
  return g*h-u*v+(c+d)*g+(a+e)*h+b*(u+v)+(a+b+c)*r+(d+e)*q+r*q+(a+b+c+d+e)*z;
}
function forestMinimum(w,H) {
  const [a,b,c,d,r,q,z]=OUTSIDE.map(i=>w[i]);
  if (H<=z) { const s=Array(16).fill(0);s[9]=H;return {cost:0,s}; }
  const x=Math.max(r,q),y=Math.min(r,q),L=H-z;
  let best=null;
  const gc=[0,a,a+c], hc=[0,d,b+d], kc=[0,x,x+y];
  function candidate(g,h) {
    const k=L-g-h;
    if (g<0 || g>a+c || h<0 || h>b+d || k<0 || k>x+y) return;
    const u=Math.min(g,a),v=Math.min(h,d);
    const cost=g*h-u*v+x*Math.max(0,k-x);
    if (best && best.cost<=cost) return;
    const s=Array(16).fill(0);
    s[1]=u;s[2]=g-u;s[7]=v;s[6]=h-v;s[9]=z;
    const [larger,smaller]=r>=q ? [12,14] : [14,12];
    s[larger]=Math.min(x,k);s[smaller]=k-s[larger];
    best={cost,s};
  }
  for (const g of gc) for (const h of hc) candidate(g,h);
  for (const g of gc) for (const k of kc) candidate(g,L-g-k);
  for (const h of hc) for (const k of kc) candidate(L-h-k,h);
  return best;
}
function brute(w,H) {
  let best=Infinity,visits=0;
  const s=Array(16).fill(0);
  for(let pivot=0;pivot<7;pivot++) {
    const i=OUTSIDE[pivot],others=OUTSIDE.filter((_,j)=>j!==pivot);
    for(let m=0;m<64;m++) {
      let tally=0;
      for(let j=0;j<6;j++) {
        const k=others[j];s[k]=(m>>j&1)*w[k];tally+=s[k];
      }
      s[i]=H-tally;
      if(s[i]<0 || s[i]>w[i]) continue;
      visits++; best=Math.min(best,integerEnergy(s,OUTSIDE));
    }
  }
  return {cost:best,visits};
}
function run() {
  const expect=['1-6','2-6','2-7','12-14'];
  const actual=[];
  for (let i=0;i<16;i++) for(let j=i+1;j<16;j++)
    if(OUTSIDE.includes(i)&&OUTSIDE.includes(j)&&physicalEdge(i,j)) actual.push(i+'-'+j);
  if(actual.join()!==expect.join()) throw Error('wrong exterior edges');
  const coefficient=[];
  for (let j=0;j<SITES.length;j++) for(let i=0;i<=j;i++) {
    const s=Array(16).fill(0);s[SITES[i]]++;s[SITES[j]]++;
    if (integerEnergy(s,SITES)!==factorEnergy(s)) throw Error('bad factorization');
    coefficient.push([i,j]);
  }
  let state=22526,rand=m=>((state=(Math.imul(state,1664525)+1013904223)>>>0)%m);
  let profiles=0,total=0,visits=0,maximum=0;
  function test(w, hs) {
    profiles++;
    for(const H of hs) {
      const f=forestMinimum(w,H), b=brute(w,H);
      if(!f||!Number.isInteger(f.cost)||f.cost!==b.cost ||
          integerEnergy(f.s,SITES)!==f.cost ||
          f.s.reduce((a,x)=>a+x,0)!==H || f.s.some((v,i)=>v<0||v>w[i]))
        throw Error('physical witness mismatch '+JSON.stringify([w,H,f,b]));
      total++; visits+=b.visits; maximum=Math.max(maximum,f.cost);
    }
  }
  for(let n=0;n<2187;n++) {
    let code=n;const w=Array(16).fill(0);
    for(let i of OUTSIDE) {w[i]=code%3;code=Math.floor(code/3);}
    const N=w.reduce((a,b)=>a+b,0);test(w,Array.from({length:N+1},(_,i)=>i));
  }
  for(let n=0;n<12000;n++) {
    const w=Array(16).fill(0);for(let i of SITES)w[i]=rand(101);
    if(integerEnergy(w,SITES)!==factorEnergy(w)) throw Error('full original');
    const N=OUTSIDE.reduce((t,i)=>t+w[i],0);
    test(w,[rand(N+1)]);
  }
  return {induced_mask:22526,sites:SITES,outside:OUTSIDE,edges:actual,
      quadratic_monomial_checks:coefficient.length,distinct_capacity_profiles:profiles,
      minimum_queries:total,brute_endpoint_visits:visits,maximum_raw_test_cost:maximum};
}

function fullGivenTotals(w,H,g,h,k) {
  const A=[3,4,5,8,10], C=A.reduce((t,i)=>t+w[i],0);
  const loz=Math.max(0,H-g-h-k-C), hiz=Math.min(w[9],H-g-h-k);
  if(g<0||g>w[1]+w[2]||h<0||h>w[6]+w[7]||k<0||k>w[12]+w[14]||loz>hiz) return null;
  let best=null;
  for(const u of new Set([Math.max(0,g-w[2]),Math.min(w[1],g)]))
    for(const v of new Set([Math.max(0,h-w[6]),Math.min(w[7],h)]))
      for(const r of new Set([Math.max(0,k-w[14]),Math.min(w[12],k)])) {
        const q=k-r,prices=[h+r,u+v+r,g+r,g+q,h+q];
        const sorted=A.map((i,j)=>[i,prices[j]]).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
        const Z=new Set([loz,hiz]);
        let sum=0;for(const [i] of sorted) {sum+=w[i];const z=H-g-h-k-sum;if(z>=loz&&z<=hiz)Z.add(z);}
        for(const z of Z) {
          let residual=H-g-h-k-z;
          const f=Array(16).fill(0);
          f[1]=u;f[2]=g-u;f[7]=v;f[6]=h-v;f[12]=r;f[14]=q;f[9]=z;
          for(const [i] of sorted){f[i]=Math.min(residual,w[i]);residual-=f[i];}
          if(residual) throw Error('greedy failed');
          const c=factorEnergy(f);
          if(best===null||c<best.cost) best={cost:c,s:f};
        }
      }
  return best;
}
function bruteTotals(w,H,g,h,k){
  const a=[3,4,5,8,10,9],s=Array(16).fill(0);let best=Infinity,n=0;
  for(let u=Math.max(0,g-w[2]);u<=Math.min(g,w[1]);u++)
  for(let v=Math.max(0,h-w[6]);v<=Math.min(h,w[7]);v++)
  for(let r=Math.max(0,k-w[14]);r<=Math.min(k,w[12]);r++){
    s[1]=u;s[2]=g-u;s[7]=v;s[6]=h-v;s[12]=r;s[14]=k-r;
    const leftover=H-g-h-k;
    function walk(j,rem) {
      if(j===a.length) {
        if(rem===0) {n++;best=Math.min(best,integerEnergy(s,SITES));}
        return;
      }
      const i=a[j];for(let f=0;f<=Math.min(w[i],rem);f++){s[i]=f;walk(j+1,rem-f);}
    }
    walk(0,leftover);
  }
  return [best,n];
}
function checkTotals(){
  let seed=29731;const rnd=m=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%m;
  let checks=0,points=0;
  for(let n=0;n<6000;n++){
    const w=Array(16).fill(0);for(const i of SITES) w[i]=rnd(5);
    const g=rnd(w[1]+w[2]+1),h=rnd(w[6]+w[7]+1),k=rnd(w[12]+w[14]+1);
    const H=g+h+k+rnd([3,4,5,8,10,9].reduce((t,i)=>t+w[i],0)+1);
    const f=fullGivenTotals(w,H,g,h,k),[c,visits]=bruteTotals(w,H,g,h,k);
    if(!f||f.cost!==c||integerEnergy(f.s,SITES)!==c||f.s.reduce((a,b)=>a+b)!==H)throw Error('fixed mass failure');
    checks++;points+=visits;
  }
  return {fixed_mass_profiles:checks,full_box_selectors:points};
}
export { physicalEdge, integerEnergy, forestMinimum, fullGivenTotals };
if (import.meta.url === "file://"+process.argv[1]) console.log(JSON.stringify({exterior:run(),full:checkTotals()},null,2));
