export function table(){
 const normalize=n=>(n%10+10)%10;
 const traces=[[4,0],[1,1],[-1,1],[1,-1],[-1,-1],[-4,0],[-1,-1],[1,-1],[-1,1],[1,1]];
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]], times=(a,k)=>[a[0]*k,a[1]*k];
 const delta=(a,b)=>plus(a,times(b,-1));
 function norm(terms){
  let u=[0,0];for(let i=0;i<terms.length;i++)for(let j=i;j<terms.length;j++){
   const [r,c]=terms[i],[s,d]=terms[j];u=plus(u,i===j?[2*c*c,0]:times(traces[normalize(r-s)],c*d));
  }
  return u;
 }
 function positive([a,b]){
  if(b===0)return a>0;if(a===0)return b>0;
  if(a>0&&b>0)return true;if(a<0&&b<0)return false;
  return a>0?a*a>5*b*b:5*b*b>a*a;
 }
 const subset=[],leaves=[],far=[];
 for(let k=0;k<10;k++){
  const early=[];
  for(const s of [1,3]){
   const d=norm([[0,1],[2*s,-1]]);
   for(const [at,j]of [["A",0],["B",2*s]]){
    const gap=delta(norm([[k*s,1],[j,-1]]),d);
    if(positive(gap))early.push({s,at,gap});
   }
  }
  if(!early.length)subset.push(k);else far.push({k, ...early.find(e=>e.s===1)});
  const escapes=[];
  for(const s of [1,3]){
    const r=norm([[0,1],[2*s,-1]]);
    for(const [at,sub]of [["O",[]],["A",[[0,-1]]],["B",[[2*s,-1]]]]){
      const gap=delta(norm([[s,1],[k*s,1],...sub]),r);
      if(positive(gap))escapes.push({s,at,gap});
    }
  }
  leaves.push({k,first_exclusion:escapes[0]??null});
 }
 if(subset.join(",")!=="0,1,2"||leaves.filter(x=>!x.first_exclusion).map(x=>x.k).join(",")!=="6")throw Error("pentagonal local lemma failed");
 return {interpretation:"Each listed gap [a,b] is twice (squared separation minus squared diameter), equal to a+b*sqrt(5). The native sign comparison uses exact integers.",first_far:far,small_arc_step_indices:subset,third_neighbor_outgoing:leaves};
}
