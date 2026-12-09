function audit(){
 const counts={subsets:0,sidon:0,budgets:0,collisionDecompositions:0,flipChecks:0,degreeChecks:0}; 
 const assert=(a,msg)=>{if(!a)throw Error(msg)};
 for(let mask=0;mask<(1<<14);mask++){
  counts.subsets++;let A=[];for(let a=1;a<=14;a++)if(mask&(1<<(a-1)))A.push(a);
  let gaps=new Map(),ok=true;for(let j=0;j<A.length;j++)for(let i=0;i<j;i++){let d=A[j]-A[i];if(gaps.has(d))ok=false;gaps.set(d,[A[i],A[j]]);}if(!ok)continue;counts.sidon++;
  for(let H=2;H<=9;H++)for(let B=H;B<=Math.min(H+2,13);B++)for(let C=B+1;C<=14;C+=Math.max(1,Math.floor((14-B)/2))){
   let P=A.filter(a=>a<=H), R=A.filter(a=>a>B&&a<=C), m=P.length,n=R.length;
   let blocks=Array.from({length:Math.ceil((C-B)/H)},(_,j)=>R.filter(a=>a>B+j*H&&a<=B+(j+1)*H));
   for(let K=1;K<=Math.min(H,4);K++){
    const q=Math.ceil((2*H-1)/(K+1));let close=0,sameP=0,sameR=0,sameDir=0,opp=0,mixed=0,ss=0;
    let deg=new Map(),flips=new Set();
    for(let Rj of blocks){ss+=Rj.length**2;let sums=[];
      for(let p of P)for(let r of Rj)sums.push([p+r,p,r]);
      assert(new Set(sums.map(t=>t[0])).size===sums.length,"sumset injective");
      let cj=0;
      for(let i=0;i<sums.length;i++)for(let j=i+1;j<sums.length;j++){
        let [a,p,r]=sums[i],[b,s,t]=sums[j];if(Math.abs(a-b)>K)continue;assert(a!==b,"zero collision");cj++;
        if(p===s)sameP++;else if(r===t)sameR++;else if((p-s)*(r-t)>0)sameDir++;else opp++;
      }
      close+=cj;assert(2*q*cj>=sums.length**2-q*sums.length,"block Cauchy");
      for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)for(let k=0;k<Rj.length;k++)for(let l=k+1;l<Rj.length;l++){
        let x=P[i],y=P[j],z=Rj[k],w=Rj[l],d=y-x,e=w-z;
        if(Math.abs(d-e)>K)continue;assert(d!==e,"gap collision");mixed++;deg.set(d,(deg.get(d)||0)+1);
        let p=z-x,t=w-y;assert(p>0&&t>0&&t-p===e-d&&gaps.get(p)[0]===x&&gaps.get(t)[0]===y,"flip");
        let key=[Math.min(p,t),Math.max(p,t)].join(":");assert(!flips.has(key),"flip injective");flips.add(key);counts.flipChecks++;
      }
    }
    assert(opp===mixed&&close===sameP+sameR+sameDir+mixed,"decomposition");
    assert(sameP<=m*K&&sameR<=n*K&&sameDir<=K*K,"degeneracy");
    assert(2*q*(mixed+K*(m+n)+K*K)>=m*m*ss-q*m*n,"budget");
    assert([...deg.values()].every(v=>v<=2*K)&&mixed<=2*K*deg.size,"degree");
    counts.budgets++;counts.collisionDecompositions++;counts.degreeChecks++;
   }
  }
 }
 return counts;
}
console.log(JSON.stringify(audit(), null, 2));
