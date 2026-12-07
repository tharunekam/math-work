// All ordered choices of the remaining points after fixing four independent
// projective points as the coordinate basis. Counts are not orbit counts.
const coordinate = (x,k) => Math.floor(x / 3**k) % 3;
function add(x,y) {
  let z=0;
  for(let k=0;k<4;k++) z+=3**k*((coordinate(x,k)+coordinate(y,k))%3);
  return z;
}
function normalize(x) {return Math.min(x,add(x,x));}
const pg = Array.from({length:80},(_,j)=>j+1).filter(x=>x===normalize(x));
const basis=[1,3,9,27];
const extra=pg.filter(x=>!basis.includes(x));
function secants(x,y){return [normalize(add(x,y)),normalize(add(x,add(y,y)))];}
function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
function choose(a,k) {
  if(!k) return [[]];
  const result=[];
  for(let i=0;i<=a.length-k;i++) for(const tail of choose(a.slice(i+1),k-1))
    result.push([a[i],...tail]);
  return result;
}
function leastOmissions(edges,quads,host,budget) {
  const forced=new Set();
  const clauses=[];
  const isProtected=e=>host!==null && e.every(x=>host.includes(x));
  for(const q of quads) {
    if(q===host) continue;
    for(const [a,b] of [[0,1],[0,2],[0,3]]) {
      const c=[0,1,2,3].filter(i=>i!==a&&i!==b);
      const p=edges.findIndex(e=>e.includes(q[a])&&e.includes(q[b]));
      const t=edges.findIndex(e=>e.includes(q[c[0]])&&e.includes(q[c[1]]));
      if(isProtected(edges[p])&&isProtected(edges[t]))throw Error('distinct four-caps shared three marks');
      if(isProtected(edges[p]))forced.add(t);
      else if(isProtected(edges[t]))forced.add(p);
      else clauses.push([p,t]);
    }
  }
  let best=budget+1;
  function search(set) {
    if(set.size>=best)return;
    const next=clauses.find(([i,j])=>!set.has(i)&&!set.has(j));
    if(!next){best=set.size;return;}
    next.forEach(x=>{set.add(x);search(set);set.delete(x);});
  }
  search(forced);
  return best;
}
export function solidAudit(n) {
  const counts={basis_augmentations:0,caps:0,cap_quad_counts:{},admissible_no_host:0,
    admissible_with_a_host:0,feasible_rooted_cap_host_minimum:{}};
  for(const extraPoints of choose(extra,n-4)) {
    counts.basis_augmentations++;
    const pts=[...basis,...extraPoints], occupied=new Set(pts);
    const edges=choose(pts,2), buckets=new Map();
    let cap=true;
    for(const edge of edges) for(const s of secants(...edge)) {
      if(occupied.has(s)){cap=false;break;}
      if(!buckets.has(s))buckets.set(s,[]);
      buckets.get(s).push(edge);
    }
    if(!cap) continue;
    counts.caps++;
    const quads=new Map();
    for(const lines of buckets.values())for(const [p,t] of choose(lines,2)){
      const q=[...p,...t].sort((a,b)=>a-b);
      if(new Set(q).size!==4)throw Error('coincident ordinary point at adjacent secants');
      quads.set(q.join(','),q);
    }
    const qs=[...quads.values()];
    counts.cap_quad_counts[qs.length]=(counts.cap_quad_counts[qs.length]||0)+1;
    let accepted=false;
    for(const host of [null,...qs]) {
      const d=leastOmissions(edges,qs,host,4);
      if(d>4)continue;
      if(host===null) counts.admissible_no_host++;
      else {accepted=true;counts.feasible_rooted_cap_host_minimum[d]=(counts.feasible_rooted_cap_host_minimum[d]||0)+1;}
      if(n===7 || host===null || qs.length!==2 || d<3)throw Error('exception structure fails');
    }
    if(accepted)counts.admissible_with_a_host++;
  }
  return counts;
}

const expected=[[6,{"basis_augmentations":630,"caps":204,"cap_quad_counts":{"2":156,"3":48},"admissible_no_host":0,"admissible_with_a_host":156,"feasible_rooted_cap_host_minimum":{"3":312}}],[7,{"basis_augmentations":7140,"caps":712,"cap_quad_counts":{"5":480,"6":232},"admissible_no_host":0,"admissible_with_a_host":0,"feasible_rooted_cap_host_minimum":{}}]];
for(const [n,stored] of expected) {
  const actual=solidAudit(n);
  if(JSON.stringify(actual)!==JSON.stringify(stored))throw Error('solid census differs for size '+n);
  console.log(JSON.stringify({n,...actual}));
}
