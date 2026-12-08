function audit(){
let graphs=0,graphHallChecks=0,cores=0,bipartiteCores=0,phaseCases=0,phaseFailures=0,phaseHallChecks=0,positiveControls=0,pairSelections=0,weightedChecks=0,lowerCases=0,lowerCollisions=0;
const assert=(b,msg)=>{if(!b)throw Error(msg)};
function comp(E){
 const adj=new Map();for(let i=0;i<E.length;i++)for(const x of E[i]){if(!adj.has(x))adj.set(x,[]);adj.get(x).push(i)}
 const seen=new Set(),out=[];
 for(const x of adj.keys())if(!seen.has(x)){const v=[x],ids=new Set();seen.add(x);for(let j=0;j<v.length;j++)for(const i of adj.get(v[j])){ids.add(i);for(const y of E[i])if(!seen.has(y)){seen.add(y);v.push(y)}}out.push({v,e:[...ids]})}
 return out;
}
function match(E){const own=new Map();function visit(i,S){for(const x of E[i])if(!S.has(x)){S.add(x);if(!own.has(x)||visit(own.get(x),S)){own.set(x,i);return true}}return false}return E.every((_,i)=>visit(i,new Set()))}
function core(E){const c=comp(E).find(c=>c.e.length>c.v.length);if(!c)return null;const ids=[],extra=[],p=new Map(c.v.map(v=>[v,v]));function root(x){while(p.get(x)!==x)x=p.get(x);return x}
 for(const i of c.e){const [a,b]=E[i],x=root(a),y=root(b);if(x===y)extra.push(i);else{p.set(x,y);ids.push(i)}}
 let R=ids.concat(extra.slice(0,2));assert(extra.length>=2,"extra");while(true){const deg=new Map();for(const i of R)for(const x of E[i])deg.set(x,(deg.get(x)||0)+1);const old=R.length;R=R.filter(i=>E[i].every(x=>deg.get(x)>=2));if(R.length===old)break}
 const F=R.map(i=>E[i]),V=comp(F);assert(V.length===1&&F.length===V[0].v.length+1,"excess");const deg=new Map();for(const e of F)for(const x of e)deg.set(x,(deg.get(x)||0)+1);assert([...deg.values()].every(d=>d>=2),"min degree");const high=[...deg.values()].filter(d=>d>2).sort();assert(high.join(",")==="4"||high.join(",")==="3,3","kernel");assert(F.length>=5,"min size");
 const col=new Map([[V[0].v[0],0]]),Q=[V[0].v[0]];let bip=true;for(let j=0;j<Q.length;j++)for(const [a,b] of F){let y=a===Q[j]?b:b===Q[j]?a:null;if(y===null)continue;if(!col.has(y)){col.set(y,1-col.get(Q[j]));Q.push(y)}else if(col.get(y)===col.get(Q[j]))bip=false}
 if(bip){assert(F.length>=6,"bip size");bipartiteCores++}cores++;return R;
}
for(let n=1;n<=6;n++){const all=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)all.push([i,j]);for(let mask=0;mask<2**all.length;mask++){const E=all.filter((_,i)=>(mask>>i)&1),c=core(E);assert(match(E)===!c,"graph Hall");graphs++;graphHallChecks++}}
function phases(P,fn){const a=[];function go(i){if(i===P.length){fn(a);return}for(let u=0;u<P[i];u++){a[i]=u;go(i+1)}}go(0)}
for(const P of [[3,5,7,11],[3,5,7,11,13,17]]){phases(P,a=>{const E=P.map((p,i)=>[a[i],a[i]+p]);const c=core(E);assert(match(E)===!c,"phase Hall");phaseCases++;phaseHallChecks++;if(c)phaseFailures++})}
const P=[31,37,43,61,67,73],a=[12,6,0,12,6,0],E=P.map((p,i)=>[a[i],a[i]+p]);assert(core(E)!==null&&!match(E),"positive arithmetic");positiveControls++;
for(const F of [[[0,1],[1,2],[2,3],[3,0],[0,4],[4,5],[5,6],[6,0]],[[0,1],[1,2],[2,3],[3,0],[4,5],[5,6],[6,7],[7,4],[3,4]]]){assert(core(F)!==null,"positive graph");positiveControls++}
// Exhaust all pair selections in an explicit deficient two-term family, and
// small three-term nondeficient examples. Compare rainbow-core union bound
// exactly, using a common integer denominator.
for(const rows of [E,[[0,3,6],[0,5,10],[1,8,15],[2,13,24],[3,16,29],[4,21,38]],[[0,31,62],[2,39,76],[4,47,90],[6,67,128],[8,75,142],[10,83,156]]]){
 const opts=rows.map(R=>R.flatMap((x,i)=>R.slice(i+1).filter(y=>(y-x)%2!==0).map(y=>[x,y])));
 const K=opts[0].length;assert(opts.every(O=>O.length===K),"same K");const chosen=[],witness=new Map();let fails=0,total=0;
 function go(i){if(i===opts.length){total++;pairSelections++;const c=core(chosen);if(c){fails++;const key=c.slice().sort((a,b)=>a-b).map(j=>j+":"+chosen[j].join(",")).join("|");witness.set(key,c.length)}return}for(const e of opts[i]){chosen[i]=e;go(i+1)}}go(0);
 const numerator=[...witness.values()].reduce((v,e)=>v+BigInt(K)**BigInt(rows.length-e),0n),den=BigInt(K)**BigInt(rows.length);assert(numerator>=BigInt(fails),"weighted union");
 if(fails===total)assert(BigInt(witness.size)>=BigInt(K)**6n,"rainbow cores");weightedChecks++;
}
// Conditional singleton collision exact counts over small prime phase boxes.
// H slots, common central interval where each selected prime has exactly one hit.
for(const P0 of [[5,7],[7,11,13],[11,13,17]]){const H=Math.max(...P0)+1,Y=Math.min(...P0),lo=H-Y,hi=Y-1;if(lo>hi)continue;phases(P0,a=>{const seen=new Set();let collision=false;for(let i=0;i<P0.length;i++)if(a[i]>=lo&&a[i]<=hi){const hits=[];for(let x=a[i];x<H;x+=P0[i])hits.push(x);assert(hits.length===1,"singleton");if(seen.has(a[i]))collision=true;seen.add(a[i])}if(collision){const R=P0.map((p,i)=>{const s=[];for(let x=a[i];x<H;x+=p)s.push(x);return s});assert(!match(R),"singleton obstruction");lowerCollisions++}lowerCases++})}
return {graphs,graphHallChecks,cores,bipartiteCores,phaseCases,phaseFailures,phaseHallChecks,positiveControls,pairSelections,weightedChecks,lowerCases,lowerCollisions,failures:0};
}
console.log(JSON.stringify(audit()));
