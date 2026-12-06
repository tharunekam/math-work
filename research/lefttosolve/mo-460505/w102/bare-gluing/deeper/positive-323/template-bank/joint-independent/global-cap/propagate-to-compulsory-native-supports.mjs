// Each required signed long orbit meeting a native line determines which host must contain it.
export function supportImplicationProjection(g,rosters,edgeRows,mask,equations){const N=g.N,native=new Map(),flat=rosters.map(lane=>lane.map(h=>({...h,signature:new Set(h.cells.map(([d,t])=>normalized(d,t))),points:new Set(h.space)}))),has=(d,t)=>!!(mask[(d*N+t)>>3]&(1<<((d*N+t)&7))),included=(a,t)=>t?[a,g.rep[g.add(a,t)],g.rep[g.sub(a,t)]]:[a];
 function normalized(d,t){return (t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)*N+t;}
 for(let s=0;s<g.initial.length;s++)for(const d of [...g.initial[s].axes,g.initial[s].hole])native.set(d,s);
 const edges=new Map();for(const[raw,ys]of edgeRows){const n=k=>normalized(k/N|0,k%N),x=n(raw);if(!edges.has(x))edges.set(x,new Set);for(const y of ys)edges.get(x).add(n(y));}
 const out=[],refuted=[],restricted=[],rowsDenied=[];
 function capBad(p){for(let j=1;j<p.length;j++)for(let i=0;i<j;i++)if(p.includes(g.rep[g.add(p[j],p[i])])||p.includes(g.rep[g.sub(p[j],p[i])]))return true;return false;}
 function extend(S){for(const[a,b]of equations)if(S.has(a)||S.has(b)){S.add(a);S.add(b);}return S;}
 for(const start of edges.keys()){if(has(start/N|0,start%N))continue;const kset=new Set([start]),parent=[[start,null]];for(const x of kset)for(const y of edges.get(x)||[])if(!kset.has(y)){kset.add(y);parent.push([y,x]);}
  const signed=new Map(),fshort=new Set([1]),flong=new Map(),holes=new Map(),lines=[],needed=new Set;let fail=null;
  for(const k of kset){const t=k%N,d=k/N|0,axes=included(d,t);if(axes.some(x=>has(x,t))){fail=['previous negative signed cell',k];break;}for(const x of axes){if((g.D[x]>=0&&g.D[x]!==t)||(signed.has(x)&&signed.get(x)!==t)){fail=['incompatible physical signed cells',x,t];break;}signed.set(x,t);}
   if(!t){fshort.add(d);continue;}const hole=g.rep[t],sup=[...axes,hole];for(const x of sup){flong.set(x,k);if(native.has(x))needed.add(native.get(x));}
   if(holes.has(hole)&&holes.get(hole)!==k){fail=['distinct long orbits require the same hole',hole,holes.get(hole),k];break;}holes.set(hole,k);lines.push({k,sup});if(fail)break;}
  extend(fshort);const ps=[...fshort];if(!fail&&ps.some(x=>flong.has(x)||has(x,0)||g.D[x]>0))fail=['forbidden compulsory short',ps.find(x=>flong.has(x)||has(x,0)||g.D[x]>0)];if(!fail&&capBad(ps))fail=['collinear compulsory shorts',ps];
  if(fail){refuted.push({start,parent,fail});continue;}
  function accepts(h){for(const L of lines)if(L.sup.some(x=>h.points.has(x))&&!h.signature.has(L.k))return false;const all=extend(new Set([...ps,...h.short]));for(const x of all)if(flong.has(x)||g.D[x]>0||has(x,0)||(h.points.has(x)&&!h.short.includes(x)))return false;return !capBad([...all]);}
  const counts=[],by=new Map;for(const s of needed){const all=flat[s].filter(accepts);counts.push([s,all.length]);by.set(s,all);if(all.length===0){fail=['whole mandatory native support excluded',s];break;}}
  if(!fail)for(let s=0;s<flat.length;s++)if(!needed.has(s)&&!flat[s].some(accepts)){fail=['whole mandatory native support excluded',s];break;}
  if(fail){refuted.push({start,parent,fail,compulsory:counts});continue;}
  let pairs=0;for(const[t,list]of by)for(const[s,l]of by)if(t<s){
    let witness=null;for(const h of list){for(const b of l){const both=h.space.filter(x=>b.points.has(x));if(both.length>1||both.some(x=>!h.short.includes(x)||!b.short.includes(x)))continue;const A=extend(new Set([...ps,...h.short,...b.short]));if([...A].some(x=>(h.points.has(x)&&!h.short.includes(x))||(b.points.has(x)&&!b.short.includes(x))||g.D[x]>0||has(x,0)||flong.has(x))||capBad([...A]))continue;witness=[h.id,b.id];break;}if(witness)break;}
    pairs++;if(!witness){fail=['two whole compulsory native supports cannot choose a compatible pair',t,s];break;}}
  if(fail){refuted.push({start,parent,fail,compulsory:counts});continue;}
  for(const [s,rows]of by)if(rows.length<=10)restricted.push({start,required_native_support:s,exact_ids:rows.map(h=>h.id),forced:parent});
  out.push([start,counts,pairs]);}
 return{tested:out.length+refuted.length,refuted,counts:out,small_compulsory_domains:restricted};}
