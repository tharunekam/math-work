const {isoms,factorTables}=require('./factorizations.cjs');
// Fix the three order-five invariant matchings, then enumerate all possible moving matching orbits.
function orderFiveInputs(){
 const ids=n=>Array.from({length:n},(_,i)=>i);
 const g=x=>x<4?x:4+5*Math.floor((x-4)/5)+(x-4+1)%5;
 const ep=(x,y)=>14*Math.min(x,y)+Math.max(x,y),dec=e=>[Math.floor(e/14),e%14];
 const tr=e=>ep(...dec(e).map(g));
 const fixed=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]].map((edges,d)=>[...edges,...ids(5).map(i=>[4+i,9+(i+d)%5])]);
 const used=new Set(fixed.flatMap(m=>m.map(([x,y])=>ep(x,y))));
 const orbit=new Map();let k=0;
 for(let x=0;x<14;x++)for(let y=0;y<x;y++){
  let e=ep(x,y);if(used.has(e)||orbit.has(e))continue;for(let j=0;j<5;j++){orbit.set(e,k);e=tr(e)}k++;
 }
 if(k!==14||orbit.size!==70)throw Error('orbit count');
 const groups=new Map(),all=[];
 function pick(left,mask,edges){
  if(!left){
   const rotated=[...Array(5)].reduce((p,_,i)=>p.concat([i===0?[...edges].sort((a,b)=>a-b):p.at(-1).map(tr).sort((a,b)=>a-b)]),[]);
   if(rotated.map(m=>m.join(',')).sort()[0]!==rotated[0].join(','))return;
   const row={mask,edges:rotated};
   if(!groups.has(mask))groups.set(mask,[]);groups.get(mask).push(all.length);all.push(row);return;
  }
  const bit=left&-left,x=31-Math.clz32(bit);left^=bit;
  for(let pool=left;pool;pool&=pool-1){
   const b=pool&-pool,y=31-Math.clz32(b),e=ep(x,y),o=orbit.get(e);
   if(o===undefined||mask>>o&1)continue;
   edges.push(e);pick(left^b,mask|(1<<o),edges);edges.pop();
  }
 }
 pick((1<<14)-1,0,[]);
 let pairs=[];
 for(const [mask,choices] of groups)if(mask<(16383^mask)){const other=groups.get(16383^mask);if(other)for(const i of choices)for(const j of other)pairs.push([i,j]);}
 return {fixed,all,pairs,groups,decode:dec,g};
}
function markedFiveRepresentatives(input){
 const {fixed,all,pairs,decode,g}=input,ids=n=>Array.from({length:n},(_,i)=>i);
 const perms=a=>a.length?a.flatMap(x=>perms(a.filter(y=>y!==x)).map(b=>[x,...b])):[[]];
 const edge=(x,y)=>14*Math.min(x,y)+Math.max(x,y), key=m=>[...m].sort((a,b)=>a-b).join(',');
 const fixedKeys=new Set(fixed.map(m=>key(m.map(e=>edge(...e)))));
 const transforms=[];
 for(const pf of perms([0,1,2,3]))for(let swap=0;swap<2;swap++)for(let mul=1;mul<=4;mul++)for(let shift=0;shift<5;shift++){
  const p=[...pf,...ids(5).map(i=>(swap?9:4)+(mul*i)%5),...ids(5).map(i=>(swap?4:9)+(mul*i+shift)%5)];
  if(fixed.every(m=>fixedKeys.has(key(m.map(([x,y])=>edge(p[x],p[y]))))))transforms.push(p);
 }
 if(transforms.length!==16)throw Error('normalizer');
 const orbitIndex=new Map();all.forEach(({edges},i)=>edges.forEach(row=>orbitIndex.set(key(row),i)));
 const actions=transforms.map(p=>all.map(({edges})=>orbitIndex.get(key(edges[0].map(e=>edge(...decode(e).map(x=>p[x])))))));
 const reps=[],seen=new Set();
 for(const [i,j] of pairs){
  const index=Math.min(i,j)*all.length+Math.max(i,j);if(seen.has(index))continue;
  const image=new Set();for(const action of actions){const [a,b]=[action[i],action[j]];image.add(Math.min(a,b)*all.length+Math.max(a,b));}
  for(const c of image)seen.add(c);reps.push([i,j,image.size]);
 }
 if(seen.size!==pairs.length)throw Error('universe');
 return reps;
}
function vertexTypes(F){
 const stats=Array.from({length:14},()=>[0,0,0,0,0,0,0,0]);
 for(let a=0;a<13;a++)for(let b=0;b<a;b++){
  const seen=new Set();
  for(let s=0;s<14;s++)if(!seen.has(s)){
   let x=s,cc=a,cycle=[];while(!seen.has(x)){seen.add(x);cycle.push(x);x=F.partner[x][cc];cc=cc===a?b:a;}
   for(const v of cycle)stats[v][cycle.length/2]++;
  }
 }
 return stats.map(row=>row.join(','));
}
function auditAllFive(input,reps) {
 const hist={},audit=[];
 let total=0;
 for(const [i,j,multiplicity] of reps){
  const F=factorTables(input.fixed.concat(input.all[i].edges.concat(input.all[j].edges).map(m=>m.map(input.decode))));
  const types=vertexTypes(F), aut=isoms(F,F,false,types);
  hist[aut.length]=(hist[aut.length]??0)+1;
  audit.push([i,j,multiplicity,aut.length]);
  total+=multiplicity;
 }
 return {labeled:total,marked_classes:reps.length,automorphism_orders:hist,records:audit};
}
const input=orderFiveInputs();
const result=auditAllFive(input,markedFiveRepresentatives(input));
console.log(['orbit1','orbit2','multiplicity','group_order'].join(','));
for(const row of result.records)console.log(row.join(','));
console.error(JSON.stringify({normalized:result.labeled,classes:result.marked_classes,orders:result.automorphism_orders}));
