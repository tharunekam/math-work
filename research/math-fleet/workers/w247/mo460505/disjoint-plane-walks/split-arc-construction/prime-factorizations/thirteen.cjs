const {id,compose,inverse,match,isoms,factorTables}=require('./factorizations.cjs');
function orderThirteenModels(){
 const starters=match(Array.from({length:12},(_,i)=>i+1)).filter(m=>new Set(m.map(([a,b])=>Math.min(b-a,13+a-b))).size===6);
 const ids=n=>Array.from({length:n},(_,i)=>i),models=[];
 for(const [s,starter] of starters.entries()){
  const F=factorTables(ids(13).map(t=>[[t,13],...starter.map(e=>e.map(x=>(x+t)%13))]));
  const same=models.find(m=>isoms(F,m.table,true).length);
  if(same){same.starters.push(s);continue;}
  const aut=isoms(F,F),seen=new Set(),classes=[];
  for(const p of aut){
   const p2=compose(p,p);
   if(p.join()===id.join()||compose(p,p2).join()!==id.join()||p.filter((v,x)=>v===x).length!==2||seen.has(p.join()))continue;
   const orbit=new Set();
   for(const h of aut){let ih=inverse(h);for(const t of [p,p2])orbit.add(compose(compose(h,t),ih).join());}
   for(const k of orbit)seen.add(k);classes.push({generator:p,subgroups:orbit.size/2});
  }
  models.push({starters:[s],table:F,order:aut.length,classes});
 }
 return {starters:starters.length,models};
}
const z=orderThirteenModels();
const results=z.models.map(({starters,table,order,classes})=>({starters,factors:table.factors,order,classes}));
console.log(JSON.stringify(results));
