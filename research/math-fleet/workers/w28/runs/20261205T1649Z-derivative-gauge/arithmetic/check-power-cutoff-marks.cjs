"use strict";
function markedCoreAudit(){
  const limit=220000, phi=Array.from({length:limit+1},(_,i)=>i), largest=new Int32Array(limit+1),sf=new Uint8Array(limit+1).fill(1),primes=[];
  for(let p=2;p<=limit;p++)if(!largest[p]){
    primes.push(p);
    for(let m=p;m<=limit;m+=p){phi[m]-=phi[m]/p;largest[m]=p;}
    for(let m=p*p;m<=limit;m+=p*p)sf[m]=0;
  }
  let checked=0, moves=0, remotePairs=0,maxDepth=0,validMarkedBoxes=0,counters=0;const centres=[[1,2],[3,5],[2,3],[3,4],[5,7]];
  for(const [a,b] of centres){
    const timeNum=n=>n*b, defect=n=>b*phi[n]-a*n;
    for(let n=1;n<=limit;n++){if(!sf[n]||defect(n)<=0||timeNum(n)<=3*defect(n)||BigInt(largest[n])*BigInt(defect(n))**2n>BigInt(timeNum(n))**2n)continue;
      checked++;let c=n,den=defect(n);const ds=[];
      while(c>1&&largest[c]*den>timeNum(c)){
        const p=largest[c],parent=c/p,dd=defect(parent);
        if(dd<=0||timeNum(parent)*den>=timeNum(c)*dd||3*timeNum(parent)*den<timeNum(c)*dd)throw Error("incorrect deletion time");
        if(den!==dd*p-b*phi[parent])throw Error("Euler step");
        if(ds.length&&ds.at(-1)<=p)throw Error("order");
        ds.push(p);c=parent;den=dd;moves++;
      }
      if(largest[c]*defect(c)>timeNum(c))throw Error("ineligible core");
      let v=c;
      for(let i=ds.length-1;i>=0;i--){v*=ds[i];if(largest[v]!==ds[i]||largest[v]*defect(v)<=timeNum(v))throw Error("wrong inverse");}
      if(v!==n)throw Error("reconstruction");
      if(ds.length>=2)remotePairs++;maxDepth=Math.max(maxDepth,ds.length);
    }
  }
  for(const [lo,hi] of [[5,37],[16,68],[35,95],[59,129],[89,155],[120,198]]){
    const ps=primes.filter(p=>lo<p&&p<=hi),prod=ps.reduce((x,p)=>x*BigInt(p),1n),mass=ps.reduce((x,p)=>x*BigInt(p+1),1n);
    let total=0n,withMarks=0n,markedMass=0n;
    function f(j,n,mark,markFactor){if(j===ps.length){const weight=prod/n;total+=weight;withMarks+=weight*mark;markedMass+=weight*markFactor;counters++;return;}
      const p=BigInt(ps[j]);f(j+1,n,mark,markFactor);f(j+1,n*p,mark+p,markFactor*(p%3n+1n));
    }
    f(0,1n,0n,1n);
    if(total!==mass||withMarks!==ps.reduce((x,p)=>x+mass/BigInt(p+1)*BigInt(p),0n))throw Error("weighted mass");
    if(markedMass!==ps.reduce((x,p)=>x*(BigInt(p)+BigInt(p)%3n+1n),1n))throw Error("mark functional");validMarkedBoxes++;
  }
  return {max_squarefree_label:limit,rational_centres:centres,positive_labels_in_square_cutoff:checked,strict_prime_deletions:moves,labels_with_multiple_deletions:remotePairs,maximum_deletions:maxDepth,independent_product_boxes:validMarkedBoxes,marked_subset_evaluations:counters};
}
if(require.main===module) console.log(JSON.stringify(markedCoreAudit(),null,2));
module.exports={markedCoreAudit};
