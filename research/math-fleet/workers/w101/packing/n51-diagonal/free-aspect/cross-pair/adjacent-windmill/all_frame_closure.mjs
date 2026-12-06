/** Reconstruct all descendants in a rectangle stream, retaining a positive
 * geometrical recipe for each resulting inventory in each fixed frame. */
export function physicalRectangleClosure(rows,kind,allowed,bounds,expand) {
 const groups=new Map(),out=[];
 for(const [u,v,h,...data] of rows){const m=BigInt("0x"+h);
   if((m&~bounds.eligible)||!bounds.possible(m))continue;
   let origin=kind,details=data;
   if(origin<0){const i=data[0];origin=i<310?0:4;details=[origin===0?i:i-310,...data.slice(1)];}
   const key=u+"/"+v;if(!groups.has(key))groups.set(key,[u,v,new Map()]);
   groups.get(key)[2].set(h,[h,origin,...details]);
 }
 for(const [u,v,origins] of groups.values()){
   const family=expand([...origins.keys()].map(h=>BigInt("0x"+h)),allowed,bounds.eligible,bounds.possible);
   for(const m of family.positive){const p=family.recipe(m);
     out.push([u,v,p.mask,origins.get(p.root),p.replacements]);}
 }
 return out;
}
