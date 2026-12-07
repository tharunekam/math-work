'use strict';

// Input is a complete frontier at one shorter suffix length. Greedily extend
// each face once. Every minimal next face ends by the greatest extension.
function diameterParetoStripe(row,previous,stripe,stripes,engine,diameters) {
  if(!previous.length||!Number.isSafeInteger(stripes)||stripes<1||
     !Number.isSafeInteger(stripe)||stripe<0||stripe>=stripes)throw Error('invalid frontier partition');
  const n=previous[0].length+1;
  function each(ledger,lo,hi,fn) {
    if(hi<lo)return;
    const M=lo-1;
    let mask=~(ledger[11]>>BigInt(2*M+lo))&((1n<<BigInt(hi-lo+1))-1n),base=lo;
    while(mask) {
      let w=Number(mask&0xffffffffn)>>>0;
      while(w) {
        const bit=(w&-w)>>>0,x=base+31-Math.clz32(bit);
        w=(w&(w-1))>>>0;
        if(!(ledger[10]&(1n<<BigInt(M+2*x)))&&fn(x)===false)return;
      }
      mask>>=32n;base+=32;
    }
  }
  function least(seed){
    const L=engine.signedState(seed),last=seed[seed.length-1];let answer;
    each(L,last+1,3*last+1,x=>{answer=x;return false;});
    if(answer===undefined)throw Error('greedy extension missing');
    return answer;
  }
  if(diameters.length<n||diameters[0]!==0||diameters.some((v,k)=>!Number.isSafeInteger(v)||v<k))throw Error('expected proved translated diameters for all needed ranks');
  const cut=new Map();
  function thresholds(p){
    let t=cut.get(p);
    if(!t){t=p.map((_,j)=>{let z=0;for(let k=j;k<n;k++)z=Math.max(z,p[k]-diameters[k-j]);return z;});cut.set(p,t);}
    return t;
  }
  const old=previous.map(v=>[...v,least([...row,...v])]);
  let basis=old.slice();
  const height=Math.max(...old.map(v=>v[n-1]));
  const nodes=Array(n+1).fill(0);
  function ceiling(suffix) {
    const j=suffix.length;
    let c=height+1-diameters[n-1-j];
    for(const p of basis){
      let ok=true;for(let i=0;i<j;i++)if(p[i]>suffix[i]){ok=false;break;}
      if(ok)c=Math.min(c,thresholds(p)[j]);
    }
    return c;
  }
  function walk(s,L,M,faces) {
    const j=s.length;nodes[j]++;
    // All faces in this local list already have their first j entries
    // bounded by s. Later lexicographic leaves cannot dominate earlier ones.
    let cap=height+1-diameters[n-1-j];
    for(const f of faces)cap=Math.min(cap,thresholds(f)[j]);
    const found=[];
    if(M+1>=cap)return found;
    if(j===n-1) {
      each(L,M+1,cap-1,x=>{const t=[...s,x];found.push(t);basis.push(t);return false;});
      return found;
    }
    each(L,M+1,cap-1,x=>{
      if(x>=cap)return false;
      const childFaces=faces.filter(f=>f[j]<=x);
      const more=walk([...s,x],engine.addValue(L,x,M),x,childFaces);
      for(const p of more){
        faces.push(p);found.push(p);
        cap=Math.min(cap,thresholds(p)[j]);
      }
    });
    return found;
  }
  const L=engine.signedState(row),M=row[row.length-1],all=[];
  each(L,M+1,ceiling([])-1,x=>{all.push(x);});
  for(let k=stripe;k<all.length;k+=stripes){
    const x=all[k];
    if(x<ceiling([]))walk([x],engine.addValue(L,x,M),x,basis.filter(p=>p[0]<=x));
  }
  const same=(p,q)=>p.length===q.length&&p.every((v,i)=>v===q[i]);
  const improving=basis.filter(p=>!old.some(q=>same(p,q)));
  return {n,row,diameters:diameters.slice(0,n),previousSize:previous.length,stripe,stripes,initialCeiling:height,
    rootCount:all.length,rootsInStripe:all.filter((_,i)=>i%stripes===stripe).length,nodes,improving};
}
if(typeof module!=='undefined')module.exports={diameterParetoStripe};
