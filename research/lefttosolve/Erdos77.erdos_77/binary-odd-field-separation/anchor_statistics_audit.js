'use strict';

function requireTrue(p,m) { if (!p) throw Error(m); }
function choose(n,k) {
  if (k<0 || n<k) return 0n;
  let a=1n; for(let i=1;i<=k;i++) a=a*BigInt(n-i+1)/BigInt(i);
  return a;
}
function keyLists(q,n) {
  return Array.from({length:q**n},(_,w)=>Array.from({length:n},(_,i)=>Math.floor(w/q**i)%q));
}
function sideClasses(q,t,o,d) {
  const states = new Map();
  for (const keys of keyLists(q,t+d)) {
    const old=Array(q).fill(0), fresh=Array(q).fill(0), seen=Array(q).fill(false);
    for(let i=0;i<t;i++) (i<o ? old : fresh)[keys[i]]++;
    for(let i=0;i<o;i++) seen[keys[i]]=true;
    for(let i=t;i<t+d;i++) seen[keys[i]]=true;
    const cells=old.map((n,i)=>[n,fresh[i],Number(seen[i])]).filter(z=>z[0]+z[1]>0);
    cells.sort((u,v)=>u[0]-v[0]||u[1]-v[1]||u[2]-v[2]);
    const z=JSON.stringify(cells); states.set(z,(states.get(z)||0)+1);
  }
  return Array.from(states,([key,multiplicity])=>({cells:JSON.parse(key),multiplicity}));
}
function checkAnchors() {
  let cases=0,maps=0,rankComparisons=0;
  const rankCache=new Map();
  function cellRank(o,f,rowSeen,p,g,colSeen) {
    const key=[o,f,rowSeen,p,g,colSeen].join(',');
    if(rankCache.has(key)) return rankCache.get(key);
    const row=Array.from({length:o+f},(_,i)=>i<o && colSeen ? 0 : 1);
    const col=Array.from({length:p+g},(_,i)=>i<p && rowSeen ? 0 : 1);
    let index=0;
    for(const a of [row,col]) for(let i=0;i<a.length;i++) if(a[i]) a[i]=1<<index++;
    const constraints=[];
    for(let i=0;i<row.length;i++)for(let j=0;j<col.length;j++)
      if(i>=o||j>=p) constraints.push(row[i]^col[j]);
    const image=new Set();
    function parity(n){let z=0;while(n){z^=1;n&=n-1;}return z;}
    for(let z=0;z<2**index;z++) image.add(constraints.map(t=>parity(t&z)).join(''));
    const defect=constraints.length-Math.log2(image.size);
    rankCache.set(key,defect);return defect;
  }
  for(let q=2;q<=3;q++)for(let a=1;a<=4;a++)for(let c=1;c<=4;c++) {
    if(a+c>6) continue;
    for(let o=0;o<=a;o++)for(let p=0;p<=c;p++) {
      for(let da=0;da<=2;da++)for(let dc=0;dc<=2;dc++) {
        const rows=sideClasses(q,a,o,da),cols=sideClasses(q,c,p,dc);
        for(const R of rows)for(const C of cols) {
          const j=a-R.cells.length,l=c-C.cells.length;
          const x=R.cells.filter(([v,,h])=>v===0&&h).length;
          const y=C.cells.filter(([v,,h])=>v===0&&h).length;
          let defect=0;
          for(const [u,f,r] of R.cells)for(const [v,g,s] of C.cells) {
            defect+=cellRank(u,f,r,v,g,s);rankComparisons++;
          }
          requireTrue(defect<=j*l+j*y+l*x,'anchored rectangle bound');
          requireTrue(defect<=j*l+(o+p)*(x+y),'small overlap bound');
          requireTrue(j+x<=a && l+y<=c && x<=da && y<=dc,'witness budgets');
          maps+=R.multiplicity*C.multiplicity;cases++;
        }
      }
    }
  }
  return {compressed_cases:cases,raw_key_maps:maps,cell_rank_lookups:rankComparisons,independent_key_cells:rankCache.size};
}
function checkOverlap() {
  let points=0,unionChecks=0;
  for(let k=1;k<=18;k++)for(let n=2*k;n<=2*k+36;n++) {
    let total=0n;
    for(let d=0;d<=k;d++) {
      const v=k-d;
      const ways=choose(k,d)*choose(n-k,d);
      total+=ways;
      const Bnumerator=ways*(1n<<BigInt(v*(v-1)/2));
      const K=k*(k-1)/2;
      requireTrue(Bnumerator*(1n<<BigInt(k*d-d*(d+1)/2))===ways*(1n<<BigInt(K)),'exact endpoint identity');
      requireTrue(ways<=BigInt(k*n)**BigInt(d),'endpoint ratio bound');
      points++;
    }
    requireTrue(total===choose(n,k),'overlap partition');unionChecks++;
  }
  return {hypergeometric_terms:points,distributions:unionChecks};
}

console.log(JSON.stringify({conditional_anchored_arrays:checkAnchors(),exact_overlap_law:checkOverlap()},null,2));
