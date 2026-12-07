// Every finite support test is exact. A pair mask uses lexicographic K6 edges.
function replay() {
 const pairs=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)pairs.push((1<<a)|(1<<b));
 const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 const assert=(v,n)=>{if(!v)throw Error(n);};
 const includes=(l,s)=>(l&s)===s;
 const profiles=[],intersecting=[];
 for(let mask=1;mask<32768;mask++) {
   const es=pairs.map((_,i)=>i).filter(i=>mask>>i&1);
   if(es.every(i=>es.every(j=>pairs[i]&pairs[j])))intersecting.push(mask);
   if(es.length!==3&&es.length!==6)continue;
   const deg=Array(6).fill(0);for(const i of es)for(let a=0;a<6;a++)deg[a]+=pairs[i]>>a&1;
   if(es.length===3&&deg.every(x=>x===1)){profiles.push({mask,q:2});continue;}
   if(es.length===6&&deg.every(x=>x===2)){
     let reached=1;for(let t=0;t<6;t++)for(const i of es)if(pairs[i]&reached)reached|=pairs[i];
     if(reached!==63)profiles.push({mask,q:1});
   }
 }
 const M=profiles.filter(p=>p.q===2),T=profiles.filter(p=>p.q===1);
 assert(M.length===15&&T.length===10&&intersecting.length===191,'profiles');
 function coloring(a) {
   const u=a.reduce((t,p)=>t|p.mask,0);
   const cols=intersecting.filter(c=>includes(u,c)&&a.every(p=>p.q*pop(p.mask&c)===2));
   const ok=new Set(cols);
   for(const x of cols)for(const y of cols)if(x<y&&!(x&y)&&ok.has(u^x^y))return [x,y,u^x^y];
   return null;
 }
 const prisms=[];
 let mixedPrism=0,mixedShelf=0;
 for(const t of T)for(const m of M){
   const n=pop(t.mask&m.mask);
   if(n===0){prisms.push([t.mask|m.mask,m.mask]);mixedPrism++;}
   else{assert(n===2&&pop(t.mask|m.mask)===7,'two shelves');mixedShelf++;}
 }
 let pairsM=0,triplesColor=0,triplesPrism=0,pairsT=0,ttFiveSources=0;
 for(let i=0;i<M.length;i++)for(let j=0;j<i;j++){
   assert(coloring([M[i],M[j]]),'matching pair');pairsM++;
   for(let k=0;k<j;k++){
     const inp=[M[i],M[j],M[k]];if(coloring(inp)){triplesColor++;continue;}
     const u=inp.reduce((s,p)=>s|p.mask,0);
     assert(prisms.some(([p,m])=>p===u&&includes(u,m)),'triangular prism');
     triplesPrism++;
   }
 }
 for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
   const a=T[i].mask,b=T[j].mask,u=a|b;let found=0;
   for(let kept=1;kept<=63;kept++)if(pop(kept)===4){
     const es=pairs.map((x,t)=>t).filter(t=>u>>t&1&&includes(kept,pairs[t]));
     if(es.length!==5||es.filter(t=>a>>t&1).length!==3||es.filter(t=>b>>t&1).length!==3)continue;
     const pol=[0,0,0];let dyads=0;
     for(const x of es)for(const y of es)if(y<x&&!(pairs[x]&pairs[y])){
       const ax=a>>x&1,ay=a>>y&1,bx=b>>x&1,by=b>>y&1;
       pol[0]+=ax*ay;pol[1]+=ax*by+ay*bx;pol[2]+=bx*by;dyads++;
     }
     if(dyads===2&&pol.join()=== '0,2,0')found++;
   }
   assert(found,'double-triangle half polynomial');ttFiveSources+=found;pairsT++;
 }
 const S=Array.from({length:5},(_,i)=>pairs.indexOf(32|(1<<i)));
 const R=Array.from({length:5},(_,i)=>pairs.indexOf((1<<i)|(1<<((i+1)%5))));
 const wheel=S.concat(R).reduce((m,i)=>m|1<<i,0),wp=M.filter(x=>includes(wheel,x.mask));
 assert(wp.length===5,'wheel matching hull');
 for(let i=0;i<5;i++){
   const partner=wp.find(x=>x.mask>>S[i]&1);
   assert([R[(i+1)%5],R[(i+3)%5]].every(j=>partner.mask>>j&1),'rim partners');
   const rcoef=Array.from({length:5},(_,j)=>wp.find(x=>x.mask>>S[j]&1).mask>>R[i]&1);
   assert(rcoef.every((x,j)=>x===Number(j===(i+4)%5||j===(i+2)%5)),'rim sum');
   const group=idx=>idx.reduce((m,j)=>m|1<<j,0);
   const rot=(row,k)=>row[(i+k)%5];
   const coloring=[group([rot(R,0),rot(R,1),rot(S,1)]),group([rot(R,2),rot(S,2),rot(S,3)]),group([rot(R,3),rot(R,4),rot(S,4)])];
   const sub=wp.filter(x=>!(x.mask>>S[i]&1));
   const union=sub.reduce((m,p)=>m|p.mask,0);
   assert(coloring.reduce((u,c)=>u|c,0)===union,'all facet types');
   for(let g=0;g<3;g++){assert(intersecting.includes(coloring[g]),'intersecting masks');
     for(let h=0;h<g;h++)assert(!(coloring[g]&coloring[h]),'disjoint masks');
     for(const p of sub)assert(pop(p.mask&coloring[g])===1,'equitable facet');}
 }
 assert([pairsM,triplesColor,triplesPrism,mixedPrism,mixedShelf,pairsT].join()==='105,395,60,60,90,45','counts');
 // Positive integers below use common denominator 10^420 or 10^325.
 const p10=n=>10n**BigInt(n);
 assert(3n*(2n+37n)<2n*p10(5),'trimmed prism tolerance');
 assert(38n<p10(325-135),'approximate tripartite degree cube');
 assert(37n+6n*p10(325-45)<p10(325-42)/3n,'profile cyclic edit');
 assert(380n<8n**3n,'wheel cube majorant');
 assert(19n+24n*p10(280)<p10(420-138),'wheel post-facet degree');
 assert(1n+2n*(p10(420-138)+6n*p10(420-46))<p10(420-42),'wheel true shortfall');
 return {status:'verified',matching_profiles:M.length,double_triangle_profiles:T.length,nonempty_intersecting_pair_masks:intersecting.length,
  matching_pairs_equitable:pairsM,matching_triples_equitable:triplesColor,matching_triples_full_prism:triplesPrism,
  mixed_pairs_full_prism:mixedPrism,mixed_pairs_two_shelves:mixedShelf,double_triangle_pairs:pairsT,
  double_triangle_certified_five_type_halves:ttFiveSources,wheel_boundary_facets:5,
  wheel_opposites_checked:10,wheel_original_minimum_degree_shortfall:'<=1e-420',
  profile_total_variation_and_degree_shortfall:'<=1e-325'};
}
console.log(JSON.stringify(replay(),null,2));
