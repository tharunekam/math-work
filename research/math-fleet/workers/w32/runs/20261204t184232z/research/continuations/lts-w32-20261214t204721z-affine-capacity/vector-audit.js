function vectorAudit(input){
 const N=(x,y)=>x*x-x*y+y*y;
 let total={cell_pairs:0,distinct_vectors:0,vector_fibers:0,injective_pairs:0,two_cap_pairs:0,strict_over_pair_bound:0,strict_over_pin:0,all_bounds_pass:true};let rows=[];
 for(const c of input.cases)for(const stage of ["start","fixed","flexible"]){const z=c[stage];let best=0,bestPin=0;for(const ta of new Set(z.A.map(a=>a.tag)))for(const tb of new Set(z.B.map(b=>b.tag))){
   let A=z.A.filter(a=>a.tag===ta),B=z.B.filter(b=>b.tag===tb),Q=c.ps.reduce((q,p,i)=>q*(((ta>>i&1)!==(tb>>i&1))?p:1),1),P=c.P;
   let vectors=new Map;for(let a of A)for(let b of B){let x=b.x-a.x,y=b.y-a.y;vectors.set(x+","+y,[x,y])}
   let H=new Map;for(let [x,y] of vectors.values()){let l=N(x,y);H.set(l,(H.get(l)||0)+1)}
   let X=Math.max(...H.keys());let M=4*X<P*Q?1:3*X<P*Q*Q?2:Math.max(2,Math.floor(Math.cbrt(287*X/(P*Q*Q))));
   if([...H.values()].some(v=>v>M)||vectors.size<A.length+B.length-1)throw Error("bad cap");
   let lb=Math.ceil((A.length+B.length-1)/M);
   best=Math.max(best,lb);
   for(let a of A)bestPin=Math.max(bestPin,new Set(B.map(b=>N(b.x-a.x,b.y-a.y))).size);
   for(let b of B)bestPin=Math.max(bestPin,new Set(A.map(a=>N(b.x-a.x,b.y-a.y))).size);
   total.cell_pairs++;total.distinct_vectors+=vectors.size;total.vector_fibers+=H.size;total.injective_pairs+=M===1?1:0;total.two_cap_pairs+=M===2?1:0;
  }
  total.strict_over_pair_bound+=best>z.pair_lower?1:0;total.strict_over_pin+=best>bestPin?1:0;
  if(best>z.K)throw Error("lb");
  rows.push({ps:c.ps,n:c.n,stage,K:z.K,vector_bound:best,pair_bound:z.pair_lower,best_single_cell_pin:bestPin})
 }
 return {total,rows}
}
const input=JSON.parse(require('fs').readFileSync(process.argv[2]||'offset-search-results.json'));console.log(JSON.stringify(vectorAudit(input),null,2));
