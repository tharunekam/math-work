'use strict';
const {evenReflected,reflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {chartKey}=require('./verify-reflected-terminal-through-55.cjs');
const {embeddings,crossPair,selfMarks}=require('./reflected-cross-embeddings.cjs');
const {crossTranslations}=require('./reflected-cross-translations.cjs');
const {nearScreen}=require('./coherent-reflected-placements.cjs');
const shapesCache=new Map();function shapes(k,n){const key=[k,n].join();if(!shapesCache.has(key)){const z=(k%2?reflected:evenReflected)(k,n,{shapes:true}).shapes.filter(x=>x.size===n);shapesCache.set(key,[...new Map(z.map(x=>[chartKey(x.A),x.A])).values()]);}return shapesCache.get(key);}
function allShapes(k,n){return enumerateCandidates(k,false,{closedMin:n,closedMax:n,slack:n-2*k+1,shapesOnly:true}).owned;}
function pairCase(opt,exchange,shapes,allShapes,coherentExchange=false){
 const [q,h]=opt.parts,[n,m]=opt.sizes,b=opt.budget,hi=4+2*b;
 const A=exchange?allShapes(q,n):shapes(q,n),B=exchange?[]:shapes(h,m);
 let near={arrangements:0,disjoint:0,reflectionFixed:0,withRot:0,withBoth:0,compatible:0,maxTrace:0,gcd:0},far={shapePairs:0,largeLocalCannot:0,translationCannot:0,smLocalCannot:0,bothCrossCannot:0,unresolved:0},holes=[];
 if(coherentExchange&&exchange)near.exchangeEligible=0;
 function add(r){for(const k in near)if(k==='maxTrace')near[k]=Math.max(near[k],r[k]||0);else near[k]+=(r[k]||0);}
 
 function cannotT(a,v,t){if(selfMarks(a,t).trans)return false;return crossTranslations(a,v,t).twos===0;}
 for(const a of A){const partners=exchange?[a.map(([w,x,y,z])=>[w,-x,-y,z])]:B;
  for(const v of partners){
   far.shapePairs++;
   if(n+b<2*q&&(q>m+b||!embeddings(a,v,b).length)){far.largeLocalCannot++;continue;}
   {
    if(cannotT(a,v,b)||cannotT(v,a,b)){far.translationCannot++;continue;}
    if(m+b<2*h&&(h>n+b||!embeddings(v,a,b).length)){far.smLocalCannot++;continue;}
    const z=selfMarks(a,b);if(!z.rot&&!z.trans&&!crossPair(a,v,b).compatible){far.bothCrossCannot++;continue;}
   }
   far.unresolved++;if(holes.length<10)holes.push([A.indexOf(a),partners.indexOf(v)]);
  }
  if(exchange)add(nearScreen([a],partners,q,h,n,m,3,hi,[1],false,coherentExchange));
 }
 if(!exchange)add(nearScreen(A,B,q,h,n,m,3,hi,[1],true));
 return {q,h,n,m,b,exchange,large:A.length,small:B.length,far,near,holes};
}

function pairShard(inventory,start,end,requireExclusion=true,coherentExchange=false){
 const opts=inventory.spec.combos.filter(z=>z.parts.length===2);
 if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end<=start||end>opts.length)throw Error('invalid interval');
 const rows=[];
 for(let i=start;i<end;i++){const z=opts[i],equal=z.parts[0]===z.parts[1]&&z.sizes[0]===z.sizes[1];
   for(const swapped of equal?[false,true]:[false]){const r=pairCase(z,swapped,shapes,allShapes,coherentExchange);
     if(requireExclusion&&(r.far.unresolved||r.near.withBoth))throw Error('surviving pair '+JSON.stringify(r));
     rows.push({index:i,...r});}}
 return {K:inventory.spec.K,start,end,rows};
}
if(require.main===module){const [K,start,end]=process.argv.slice(2).map(Number);
 console.log(JSON.stringify(pairShard(require(K===36?'./reflected-disconnected-inventory-36.json':'./reflected-inventory-'+K+'.json'),start,end)));}
module.exports={pairShard};
