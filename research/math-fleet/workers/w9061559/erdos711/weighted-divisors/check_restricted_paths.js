"use strict";
// Independent path-level audit of the restricted midpoint argument.
// Absolute coordinates are used, including negative starts.
function tau(n){let b=0;for(let i=1;i*i<=n;++i)if(n%i===0)b+=(i*i===n?1:2);return b;}
function run(label,a,cofactors,starts,L){
  const m=cofactors.length, half=L/2, Hindex=Math.ceil(Math.log2(L))+1;
  if(L%2||L<4||new Set(cofactors).size!==m)throw Error("bad test");
  const active=new Map(), halves=[], all=new Set();
  for(let i=0;i<m;++i){
    const d=a*cofactors[i],s=starts[i];
    for(let parity=0;parity<2;parity++){
      const id=halves.length,sites=[];
      for(let j=0;j<half;++j){
        const u=s+(2*j+parity)*d;sites.push(u);all.add(u);
        if(!active.has(u))active.set(u,[]);
        active.get(u).push({id,index:j});
      }
      halves.push({row:i,sites});
    }
  }
  const cut=16*Hindex, T=Math.max(...cofactors.map(tau));
  const image=new Map(),multiplicity=new Map();
  let full=0,good=0,colliding=0,maxFibre=0,keptWorst=1;
  for(const [u,rows] of active){
    colliding+=rows.length*(rows.length-1);
    for(const mid of rows){
      const h=halves[mid.id],e=cofactors[h.row];
      let accepted=0;
      for(let k=0;k<h.sites.length;++k){
        if(k===mid.index)continue;
        const w=h.sites[k],kept=tau(2*Math.abs(k-mid.index))<=cut;
        if(kept){++accepted;if(tau(Math.abs(w-u)/a)>T*cut)throw Error("good gap");}
        for(const orig of rows){
          if(orig.id===mid.id)continue;
          ++full;if(!kept)continue;
          ++good;const origRow=halves[orig.id].row,d=a*cofactors[origRow],x=(w+u)/2;
          if(!all.has(x)||(w-2*x+starts[origRow])%d!==0)throw Error("midpoint recovery");
          const key=[d,x,w].join(",");
          image.set(key,(image.get(key)||0)+1);
          multiplicity.set(key,tau(Math.abs(w-u)/a));
        }
      }
      keptWorst=Math.min(keptWorst,accepted/(half-1));
    }
  }
  for(const [imageKey,k] of image){
    if(k>multiplicity.get(imageKey))throw Error("noninjective recovered middle period");
    maxFibre=Math.max(maxFibre,k);
  }
  if(full!==(half-1)*colliding||2*good<full||keptWorst<0.5)throw Error("restricted-path count");
  return {label,a,L,rows:m,sites:all.size,allPaths:full,goodPaths:good,
    imageTuples:image.size,maxFibre,maxCofactorDivisors:T,minKeptFraction:keptWorst};
}
function divisorGapAudit(){
  // Markov counting also permits smaller thresholds than the easy one in
  // the theorem. Force a range with rejected choices as a positive control.
  const spans=[7,19,64,211,700,1240],out=[];
  for(const len of spans){
    const H=Array.from({length:len+1},(_,i)=>i?tau(2*i):0);
    let max=0,min=len;
    for(let i=0;i<len;++i){
      let sum=0,kept=0;
      for(let j=0;j<len;++j)if(i!==j){
        const t=H[Math.abs(j-i)];sum+=t;if(t<=8*(1+Math.log(len)))++kept;
      }
      if(sum>4*len*(1+Math.log(len)))throw Error("harmonic bound");
      max=Math.max(max,sum);min=Math.min(min,kept);
    }
    out.push({halfLength:len,worstDivisorSum:max,leastKeptAtSmallerCut:min});
  }
  return out;
}
function main(){
  const e=Array.from({length:14},(_,i)=>21+i);
  return {pathTests:[run("common middle point",1,e,e.map(v=>-8*v),16),
    run("shared small factor",6,e,e.map((v,i)=>6*(-4*v+i%3)),20),
    run("independent translates",3,[4,5,7,8,9,11,13],[0,1,-3,-5,33,-8,-48],18),
    run("two parity halves",4,[1,2,3,4,5,6,7,8,9,10],[0,0,0,0,0,0,0,0,0,0],48)],
    gapTests:divisorGapAudit()};
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={run};
