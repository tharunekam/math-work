function phaseCuts(model,solve,factory,opts={}){
 const selected=new Set(model.constraints.flatMap((q,j)=>q.label.startsWith("vertex")||q.label.startsWith("pair")||q.label.startsWith("triple")&&(q.label.endsWith("min")&&q.bound<0||q.label.endsWith("max")&&q.bound===0)?[j]:[]));
 for(let t=0;t<75;t++){const use=[...selected],r=solve({options:model.options,constraints:use.map(i=>model.constraints[i])},factory,{budget_ms:opts.budget_ms||12000,maxPivots:10000});
 if(r.status==="exact-infeasible"){return {status:r.status,gap:r.gap,lower:r.lower,rhs:r.rhs,certificate:r.certificate.map(([k,w])=>[use[k],w]),round:t};}
 if(r.status!=="optimal")return {status:r.status,round:t};
 const out=[];for(let j=0;j<model.constraints.length;j++)if(!selected.has(j)){const q=model.constraints[j];let val=-q.bound,m=1;
 for(const [k,v]of q.terms){val+=v*r.primal[k];m=Math.max(m,Math.abs(v));}if(val>1e-6)out.push([j,val/m]);}
 if(!out.length)return {status:"fractionally-feasible",round:t};out.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);for(const [j]of out.slice(0,opts.batch||11))selected.add(j);
 }return {status:"round-budget"};}
module.exports=phaseCuts;