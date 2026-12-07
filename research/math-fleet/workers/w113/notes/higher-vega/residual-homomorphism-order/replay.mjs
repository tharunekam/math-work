import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const local = (path) => readFileSync(new URL(path, import.meta.url));
const data = JSON.parse(local('homomorphisms.json'));
const prior = local(data.domain_file);
if(createHash('sha256').update(prior).digest('hex') !== data.domain_sha256) throw Error('wrong prior domain file');
function auditOrder(data, original) {
  const masks = data.supports, n=masks.length, vertices=Array.from({length:16},(_,i)=>i);
  if(n!==108||JSON.stringify(masks)!==JSON.stringify(original.remaining))throw Error('Wrong original residual masks');
  function adjacent(i,j) {
    if(i>j)return adjacent(j,i);
    if(i===j)return false;
    if(j<8)return j-i>=3 && j-i<=5;
    if(i<8)return j<14 && (j-8)%3===Math.floor(i/3);
    if(j<14)return j-i===1 || j-i===5;
    return i<14 ? (i-8)%2===j-14 : i===14&&j===15;
  }
  const edges=vertices.flatMap(i=>vertices.filter(j=>i<j&&adjacent(i,j)).map(j=>[i,j]));
  if(edges.length!==41)throw Error('Wrong original graph');
  const classes=data.classes,which=new Map(),index=new Map(masks.map((m,i)=>[m,i]));
  for(const c of classes)for(const m of c.classes){if(which.has(m))throw Error('Repeated homomorphism class');which.set(m,c.rep);}
  if(classes.length!==15||which.size!==108)throw Error('Incomplete quotient');
  function verifyMap(s,t,word) {
    if(typeof word!=='string'||word.length!==16)throw Error('Invalid map format');
    const phi=word.split('').map(x=>x==='-'?-1:parseInt(x,16));
    for(const v of vertices)if((s>>v)&1){if(!(phi[v]>=0 && ((t>>phi[v])&1)))throw Error('Image escaped target');}
    else if(phi[v]!==-1)throw Error('Inactive vertex has an image');
    for(const [u,v] of edges)if(((s>>u)&(s>>v)&1)&&!adjacent(phi[u],phi[v]))throw Error('Failed edge preservation');
    return phi.reduce((m,v)=>v<0?m:(m|(1<<v)),0);
  }
  const relation=(a,b)=>data.cells[index.get(a)][index.get(b)]!==null;
  for(const m of masks){if(!relation(m,which.get(m))||!relation(which.get(m),m))throw Error('Missing equivalence maps');}
  // Independent search on the representatives. This consumes actual vertex
  // assignments and forward neighbor restrictions, without arc consistency.
  let secondNodes=0;
  function fromScratch(s,t) {
    const vs=vertices.filter(i=>(s>>i)&1),target=vertices.filter(i=>(t>>i)&1);
    const order=vs.slice().sort((a,b)=>vs.filter(v=>adjacent(v,b)).length-vs.filter(v=>adjacent(v,a)).length);
    function walk(free,dom) {
      secondNodes++;
      if(!free.length)return true;
      let v=free[0];for(const i of free)if(dom[i].length<dom[v].length)v=i;
      const rest=free.filter(x=>x!==v);
      for(const j of dom[v]){
        const trial=dom.slice();
        let consistent=true;
        for(const k of rest)if(adjacent(k,v)){
          trial[k]=dom[k].filter(b=>adjacent(j,b));
          if(!trial[k].length){consistent=false;break;}
        }
        if(consistent&&walk(rest,trial))return true;
      }
      return false;
    }
    return walk(order,vertices.map(()=>target));
  }
  for(const a of classes)for(const b of classes)
    if(fromScratch(a.rep,b.rep)!==relation(a.rep,b.rep))throw Error('Independent quotient test failed '+[a.rep,b.rep]);
  let yes=0,states=0,max=0,onto=0;
  const selected=[22526,24542],direct=Object.fromEntries(selected.map(t=>[t,[]]));
  for(let i=0;i<n;i++){
    if(data.cells[i].length!==n||data.nodes[i].length!==n)throw Error('Incomplete row');
    for(let j=0;j<n;j++){
      const s=masks[i],t=masks[j],word=data.cells[i][j],ok=word!==null,count=data.nodes[i][j];
      if(!Number.isSafeInteger(count)||count<=0)throw Error('Invalid original invocation count');
      states+=count;max=Math.max(max,count);
      if(ok!==relation(which.get(s),which.get(t)))throw Error('Wrong pullback on equivalence classes');
      if(ok){yes++;const image=verifyMap(s,t,word);
        if(selected.includes(t)){if(image!==t)throw Error('Minimal target not surjective');direct[t].push(s);onto++;}}
    }
  }
  const up=(a,b)=>relation(a.rep,b.rep);
  for(const a of classes){
    const covers=classes.filter(b=>b!==a&&up(b,a)&&!classes.some(t=>t!==a&&t!==b&&up(b,t)&&up(t,a))).map(b=>b.rep);
    if(JSON.stringify(covers)!==JSON.stringify(a.covers)||a.down!==masks.filter(m=>relation(m,a.rep)).length)throw Error('Incorrect quotient cover set');
  }
  if(yes!==data.positive||states!==data.search_nodes||max!==data.maximum_search_nodes)throw Error('Original totals mismatch');
  const union=new Set([...direct[22526],...direct[24542]]),hist={};
  for(const s of union){const size=vertices.filter(i=>(s>>i)&1).length;hist[size]=(hist[size]||0)+1;}
  return {original_masks:n,ordered_pairs:n*n,explicit_positive_maps:yes,negative_pairs:n*n-yes,equivalence_classes:classes.length,
          independently_decided_representative_pairs:classes.length**2,independent_search_nodes:secondNodes,
          arc_consistency_search_nodes:states,largest_original_search:max,surjective_maps_to_two_targets:onto,
          domains_to_22526:direct[22526].length,domains_to_24542:direct[24542].length,
          combined_domains:union.size,combined_sizes:hist,conditional_total:65536-n+union.size};
}
console.log(JSON.stringify(auditOrder(data,JSON.parse(prior)),null,2));
