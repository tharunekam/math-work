"use strict";
function audit(maxN,method){
 let out={maxN,graphs:0,maximumSets:0,separators:0,orientedCuts:0,rankChecks:0,deletionChecks:0,profileChecks:0,isolatedChecks:0,passed:true};
 function pop(x){let s=0;for(;x;x&=x-1)s++;return s}
 for(let n=0;n<=maxN;n++){
  const full=(1<<n)-1, pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  for(let gm=0;gm<(1<<pairs.length);gm++){
   const adj=Array(n).fill(0);for(let k=0;k<pairs.length;k++)if(gm>>k&1){let [i,j]=pairs[k];adj[i]|=1<<j;adj[j]|=1<<i}
   if(adj.some((m,i)=>adj.some((v,j)=>((m>>j)&1)&&(m&v))))continue;
   out.graphs++;
   const inds=[];for(let m=0;m<=full;m++)if(!adj.some((a,i)=>((m>>i)&1)&&(a&m)))inds.push(m);
   const rank=Array(full+1).fill(0);
   if(method==="components"){
    for(let m=1;m<=full;m++){let bit=m&-m,i=31-Math.clz32(bit);rank[m]=Math.max(rank[m^bit],1+rank[m&~(bit|adj[i])])}
   }else{for(let m=0;m<=full;m++)for(let I of inds)if((I&m)===I)rank[m]=Math.max(rank[m],pop(I))}
   const a=rank[full],delta=Array(a+1).fill(n+1);
   for(let z=0;z<=full;z++){let loss=a-rank[full^z];for(let s=0;s<=loss;s++)delta[s]=Math.min(delta[s],pop(z))}
   for(let S of inds)if(pop(S)===a){
    out.maximumSets++;
    let supp=adj.map((m,i)=>(S>>i&1)?m&~S:m&S);
    for(let Z=0;Z<=full;Z++){
     out.separators++;
     const R=S&Z,r=pop(R),rest=full^Z;
     let iso=0;for(let v=0;v<n;v++)if((rest>>v&1)&&!(S>>v&1)&&!(supp[v]&~Z))iso|=1<<v;
     if(rank[R|iso]>r)throw Error("isolated rank");out.isolatedChecks++;
     const test=A=>{
      const B=rest^A,s=pop(S&A),t=pop(S&B);
      if(s+r+t!==a)throw Error("partition");
      if(rank[A]>s+r||rank[B]>t+r)throw Error("rank");
      if(delta[s]>pop(A)+pop(Z)||delta[t]>pop(B)+pop(Z))throw Error("deletion");
      const U=k=>k*(k+3)/2;
      if(delta[s]>pop(Z)+U(s+r)||delta[t]>pop(Z)+U(t+r))throw Error("profile");
      out.orientedCuts++;out.rankChecks+=2;out.deletionChecks+=2;out.profileChecks+=2;
     }
     if(method==="components"){
      let rem=rest,comps=[];
      while(rem){let C=rem&-rem,old=0;while(old!==C){old=C;for(let v=0;v<n;v++)if(C>>v&1)C|=supp[v]&rest}comps.push(C);rem&=~C}
      for(let mask=0;mask<(1<<comps.length);mask++){let A=0;for(let i=0;i<comps.length;i++)if(mask>>i&1)A|=comps[i];test(A)}
     }else{
      for(let A=rest;;A=(A-1)&rest){let B=rest^A,valid=true;for(let v=0;v<n;v++)if((A>>v&1)&&(supp[v]&B)){valid=false;break}if(valid)test(A);if(A===0)break}
     }
    }
   }
  }
 }
 return out;
}
const a=audit(6,"components"),b=audit(6,"partitions");
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("independent audits disagree");
console.log(JSON.stringify(a,null,2));
