export function replaySignedLineConflict(g,flags,w){
 const get=(x)=>flags[w.fragment*g.N+x],proofs=new Map(w.steps.map((q,i)=>[q[0],[q[1],q[2],i]])),used=[],literals=[];
 const add=(a,b)=>[1,3,9,27,81,243,729].reduce((v,p)=>v+p*((Math.floor(a/p)+Math.floor(b/p))%3),0);
 function rule(x,v,why,max){
  if(why[0]!=='native line')throw Error('An unverified non-line premise would be needed');
  const [a,b]=why.slice(1);if(new Set([x,a,b]).size!==3||g.D[add(a,add(b,b))]!==add(x,add(a,b)))throw Error('Incorrect physical line');
  prove(a,1,max);prove(b,v,max);used.push([x,v,a,b]);
 }
 function prove(x,v,max){
  if(get(x)===v){literals.push([x,v]);return;}
  const row=proofs.get(x);if(get(x)||!row||row[0]!==v||row[2]>=max)throw Error('A physical signed antecedent is missing');
  rule(x,v,row[1],row[2]);
 }
 if(new Set([w.observed,w.deduced,0]).size!==3)throw Error('The final two statuses agree');
 prove(w.point,w.observed,w.steps.length);rule(w.point,w.deduced,w.why,w.steps.length);
 return {fragment:w.fragment,contradictory_point:w.point,initial_literals:literals,derived:used};
}
