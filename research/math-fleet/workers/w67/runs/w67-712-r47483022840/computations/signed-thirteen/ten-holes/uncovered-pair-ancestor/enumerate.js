function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sixClassification(){
 const n=6,bitcount=pop,vert=vertices,pm=[],tm=[],qm=[];for(let t=0;t<64;t++){const k=pop(t);if(k===2)pm.push(t);if(k===3)tm.push(t);if(k===4)qm.push(t);}
 const ix=new Map(pm.map((m,i)=>[m,i])),it=new Map(tm.map((m,i)=>[m,i]));const full=[0,1,2,3,4,5];
 const permutations=[];function p(now,left){if(!left.length){permutations.push(now);return;}for(const u of left)p([...now,u],left.filter(x=>x!==u));}p([],full);
 const maps=permutations.map(p=>({pairs:pm.map(t=>ix.get(vert(t).reduce((m,i)=>m|1<<p[i],0))),triples:tm.map(t=>it.get(vert(t).reduce((m,i)=>m|1<<p[i],0)))}));
 const transport=(mask,map)=>vert(mask).reduce((s,j)=>s|1<<map[j],0);
 const trans=pm.map(m=>tm.reduce((v,t,i)=>v|((m&t)===m?1<<i:0),0)),quads=qm.map(q=>tm.reduce((v,t,i)=>v|((t&q)===t?1<<i:0),0));
 const classes=[],registry=new Map(),lookup=[];
 for(let g=0;g<32768;g++)if([3,4].includes(pop(g))){
   if(!registry.has(g)){
    const c={g,n:pop(g),stabilizer:[],accepted:[],cores:[],masks:0};
    for(let j=0;j<permutations.length;j++){const x=transport(g,maps[j].pairs);if(!registry.has(x))registry.set(x,[classes.length,j]);if(x===g)c.stabilizer.push(j);}
    classes.push(c);
   }
   const [idx,j]=registry.get(g);lookup.push([g,idx,j]);classes[idx].masks++;
 }
 for(const c of classes){
   const m=vert(c.g).reduce((v,i)=>v|trans[i],0),required=2*pop(c.g)+4; // 10 or 12
   const reps=new Set();for(let k=m;;k=(k-1)&m){if(pop(k)===required && quads.every(q=>(q&k)!==q)){
     c.accepted.push(k);const can=Math.min(...c.stabilizer.map(i=>transport(k,maps[i].triples)));reps.add(can);
   }if(!k)break;}
   for(const k of [...reps].sort((a,b)=>a-b)){
     const covers=[];for(const [gg] of lookup)if(pop(gg)===c.n){const hit=vert(gg).reduce((v,i)=>v|trans[i],0);if((k&hit)===k)covers.push(gg);}
     c.cores.push({k,covers});
   }
 }
 return {pairMasks:pm,tripleMasks:tm,quadrupleMasks:quads,permutations,lookup,classes};
}
const z=sixClassification();console.log(JSON.stringify(z.classes.map(s=>({missing:s.g,unlabelledOrbits:s.cores,positive:s.accepted.length,labellings:s.masks})),null,2));
