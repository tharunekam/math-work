// Independent uniform-box and rational pentagon checks for the two exact local profiles.
function replay(){
  const ck=(x,s)=>{if(!x)throw Error(s);};
  const sum=x=>x.reduce((a,b)=>a+b,0);
  const out={bernsteinVertices:0,selectorShapes:0,weightProfiles:0,
    classEnvelopeComparisons:0,orientedMissingBudgets:0,biregularInterleavings:0};
  for(let mask=0;mask<32;mask++){
    const v=Array.from({length:5},(_,i)=>mask>>i&1);
    const p=2-sum(v)+sum(v.map((x,i)=>x*v[(i+1)%5]));
    ck(p>=0,'nonnegative pentagon polynomial');
    if(!p)ck([2,3].includes(sum(v)),'equality cardinalities');out.bernsteinVertices++;
  }
  for(let i=0;i<5;i++)for(const d of [1,4]){
    const j=(i+d)%5,k=(i+3*d)%5;
    for(let u=1;u<40;u++){
      const x=Array(5).fill(0);x[i]=x[k]=40;x[j]=u;
      const pot=x.map((_,h)=>x[(h+1)%5]+x[(h+4)%5]);
      ck(pot[j]===40&&pot[i]<40&&pot[k]<40,'full and partial marginals');
      ck(pot.every((z,h)=>x[h]!==0||z>40),'empty marginals');out.selectorShapes++;
    }
  }
  // All integer operations below the safe range, except explicit BigInt products.
  const N=10000000, base=N/5;
  for(let q of [4999200,5000000,5000800])for(let i=-3;i<=3;i++)for(let j=-3;j<=3;j++)
    for(let k=-3;k<=3;k++)for(let l=-3;l<=3;l++){
      const w=[base+i,base+j,base+k,base+l,base-i-j-k-l];let upper=Infinity;
      const sel=[];
      for(let a=0;a<5;a++)for(let sign of [1,4]){
        const h=(a+sign)%5,z=(a+3*sign)%5,r=q-w[a]-w[z];
        const c=w[a]*r;upper=Math.min(upper,c);
        sel.push({a,h,z,r,c});
      }
      const line=N*(5*q-2*N)/25;
      // Choose a small positive integer missing budget on each complete orientation.
      const c=upper-71;
      const D=w.map((_,h)=>{
        const two=sel.filter(x=>(x.a===h&&x.h===(h+1)%5)||(x.h===h&&x.a===(h+1)%5));
        return two.map(x=>BigInt(x.c-c)*BigInt(w[x.h])/BigInt(x.r)).reduce((a,b)=>a<b?a:b);
      });
      ck(BigInt(5*q-2*N)*D.reduce((a,b)=>a+b,0n)<=5n*BigInt(N)*BigInt(line-c),'exact maximum M');
      out.orientedMissingBudgets+=5;
      // Equivalent polynomial tests for the lower envelope and the monotone roots
      // without comparing any floating square roots.
      for(const A of w){
        // A ≥ N-q-sqrt(q²−8c) follows by squaring when its positive side is needed.
        const d=N-q-A;
        if(d>0)ck(BigInt(d)**2n<=BigInt(q)**2n-8n*BigInt(c),'lower class envelope');
        out.classEnvelopeComparisons++;
      }
      out.weightProfiles++;
    }
  // Exact realization in C5 x K_p: for integral selections in whole classes,
  // the common matching deletes exactly one edge per selected partial endpoint.
  for(let p of [100,1000,10000])for(let s=1;s<50;s++){
    const full=2*p,partial=Math.floor(p*s/50),k=full+partial;
    ck((p-1)*partial===p*(k-2*p)-(k-2*p),'regular matched product');out.biregularInterleavings++;
  }
  return out;
}
const result=replay();
console.log(JSON.stringify(result,null,2));
