export function searchNativeCapAssignments(g,rows,clauses,forbiddenShort,maxAdditional,maxNodes,prior=null){
 const N=g.N,pairs=[[38,85],[119,1310],[314,1260],[423,460],[870,884]],grid=new Map,byKey=new Map,active=[];
 const modelKey=(a,b)=>Math.min(a,b)*N+Math.max(a,b);
 function orbit(d,t){return(t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)*N+t;}
 function signedState(k){const d=Math.floor(k/N),t=k%N,arms=t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d];if(arms.some(q=>g.D[q]>=0&&g.D[q]!==t))return-1;return arms.some(q=>g.D[q]===t)?1:0;}
 for(let i=0;i<clauses.length;i++){const c=clauses[i];if(c.some(k=>signedState(k)<0))continue;const residue=c.filter(k=>signedState(k)===0);if(!residue.length)return {root_clause:i,exhausted:true,nodes:0};for(const k of residue){if(!byKey.has(k))byKey.set(k,[]);byKey.get(k).push(residue);}active.push(residue);}
 function wrap(h){const required=new Set(h.short);for(const[a,b]of pairs)if(required.has(a)||required.has(b)){required.add(a);required.add(b);}const extra=[...new Set(h.cells.map(([d,t])=>orbit(d,t)).filter(k=>!signedState(k)))],sec=[];for(let i=0;i<h.short.length;i++)for(let j=0;j<i;j++)sec.push(modelKey(h.short[i],h.short[j]));return {s:h.support,id:h.id,space:h.space,short:h.short,required:[...required],long:h.cells.filter(x=>x[1]).map(x=>x[0]),shortPairs:sec,extra,lookup:new Set(extra)};}
 const base=g.hosts.map(wrap),table=rows.map(rr=>rr.map(wrap)),initialS=new Set(base.map(h=>h.s)),order=table.map((rr,s)=>[s,rr.length]).filter(x=>!initialS.has(x[0])).sort((a,b)=>a[1]-b[1]||a[0]-b[0]).map(x=>x[0]);
 function state(all){const P=new Set([1]),long=new Uint8Array(N),used=new Uint8Array(N),sec=new Uint8Array(N),pair=new Set,facts=new Set,assigned=new Set;
  for(const h of all){assigned.add(h.s);for(const x of h.required)P.add(x);for(const x of h.space)used[x]=1;for(const x of h.long)long[x]=1;for(const x of h.shortPairs)pair.add(x);for(const x of h.extra)facts.add(x);}
  const Q=[...P];for(let i=0;i<Q.length;i++)for(let j=0;j<i;j++){sec[g.rep[g.add(Q[i],Q[j])]]=1;sec[g.rep[g.sub(Q[i],Q[j])]]=1;}
  return{P,long,used,sec,pair,facts,assigned};
 }
 function compatible(h,t){
  if(h.long.some(x=>t.used[x]||t.P.has(x))||h.required.some(x=>t.long[x]||forbiddenShort[x]||g.D[x]>0)||h.shortPairs.some(k=>t.pair.has(k)))return false;
  const add=h.required.filter(x=>!t.P.has(x));if(t.P.size+add.length>112||add.some(x=>t.sec[x]))return false;
  for(let i=1;i<add.length;i++)for(let j=0;j<i;j++){const a=g.rep[g.add(add[i],add[j])],b=g.rep[g.sub(add[i],add[j])];if(t.P.has(a)||t.P.has(b)||add.includes(a)||add.includes(b))return false;}
  for(const k of h.extra)for(const clause of byKey.get(k)||[]){if(clause.every(v=>t.facts.has(v)||h.lookup.has(v)))return false;}
  return true;
 }
 let nodes=0,deepest=[];const terminals={empty:0,limited:0,whole:0};
 function search(chosen,depth,last){
  if(last&&['empty','exhausted'].includes(last.status))return last;
  if(nodes>=maxNodes)return last||{status:'budget'};nodes++;if(depth>deepest.length)deepest=chosen.slice(base.length).map(h=>[h.s,h.id]);
  const st=state(chosen);let best=null,support=-1;
  for(const s of order){if(st.assigned.has(s))continue;const possible=[],limit=best?best.length:Infinity;for(const h of table[s])if(compatible(h,st)){possible.push(h);if(possible.length>=limit)break;}
   if(best===null||possible.length<best.length){best=possible;support=s;}if(!possible.length){terminals.empty++;return {status:'empty',support:s};}}
  if(!best){terminals.whole++;return {status:'full partial-design assignment',choices:chosen.map(h=>[h.s,h.id])};}
  if(depth>=maxAdditional){terminals.limited++;return{status:'depth',support,number:best.length};}
  if(last?.admissible&&(last.support!==support||JSON.stringify(last.admissible)!==JSON.stringify(best.map(h=>h.id))))throw Error('Inconsistent previously recorded choices');
  const old=new Map(last?.tested||[]),tested=[];for(const h of best){const v=search([...chosen,h],depth+1,old.get(h.id));tested.push([h.id,v]);if(v.status!=='empty'&&v.status!=='exhausted')return{status:'open',support,admissible:best.map(x=>x.id),tested};}
  return{status:'exhausted',support,admissible:best.map(x=>x.id),tested};
 }
 const tree=search(base,0,prior?.tree);
 return {condition:g.hosts.map(h=>[h.support,h.id]),max_additional:maxAdditional,max_nodes:maxNodes,nodes,deepest,terminals,exhausted:tree.status==='empty'||tree.status==='exhausted',tree};
}
