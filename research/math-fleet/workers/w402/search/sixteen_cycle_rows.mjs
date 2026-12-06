/** Produce and independently verify the marked 16-cycle refutations at order 16. */
import {mkdirSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";

function ringSixteenCertificate(distance) {
  const order = 16;
  const oldLabel = [0,distance,...Array.from({length:order}, (_,i)=>i).filter(i=>i!==0 && i!==distance)];
  const vertex = Array.from({length:order}, (_,i)=>oldLabel.indexOf(i));
  const adjacent = Array(order).fill(0);
  const ring = Array.from({length:order}, (_,i)=>[vertex[i], vertex[(i+1)%order]]);
  const toggle=(u,v)=>{adjacent[u]^=1<<v;adjacent[v]^=1<<u};
  for(const [u,v] of ring) toggle(u,v);
  const targets=(mask)=>Array.from({length:order},(_,i)=>i).filter(i=>mask&(1<<i));
  function closingPaths(root) {
    const found = Array(order).fill(null);
    const path=[root];
    function go(u,seen) {
      for (const v of targets(adjacent[u] & ~seen)) {
        path.push(v);
        if ((path.length===4 || path.length===8) && !found[v]) found[v]=path.slice();
        if (path.length<8) go(v,seen | (1<<v));
        path.pop();
      }
    }
    go(root,1<<root);
    return found;
  }
  const known = new Map(), rows=[];
  function visit() {
    const key=adjacent.join(",");
    if (known.has(key)) return known.get(key);
    let pivot=-1, neighbors, paths, best=Infinity;
    for(let u=2;u<order;u++) {
      const ns=targets(adjacent[u]);
      if (ns.length>=3) continue;
      const closed=closingPaths(u);
      const available=Array.from({length:order},(_,j)=>j).filter(j=>j!==u && !ns.includes(j) && !closed[j]).length;
      if (available<best) {pivot=u;neighbors=ns;paths=closed;best=available}
      if(best===0) break;
    }
    if(pivot<0) throw Error("unclosed C4/C8-free Hamiltonian graph: "+key);
    const chords=[];
    for(let u=0;u<order;u++)for(let v=u+1;v<order;v++) {
      if(!(adjacent[u]&(1<<v)))continue;
      if((oldLabel[u]+1)%order!==oldLabel[v] && (oldLabel[v]+1)%order!==oldLabel[u]) chords.push([u,v]);
    }
    const actions=[];
    for(let j=0;j<order;j++) {
      if(j===pivot || neighbors.includes(j)) {actions.push(null);continue}
      if(paths[j]) {actions.push(paths[j]);continue}
      toggle(pivot,j);actions.push(visit());toggle(pivot,j);
    }
    const idx=rows.length;
    rows.push({pivot,seen:neighbors,chords,actions});known.set(key,idx);
    return idx;
  }
  const root=visit();
  return {distance,ring,rows,root};
}

function verifyRootCertificate(c) {
  if(c.ring.length!==16||c.root!==c.rows.length-1)throw Error("incorrect root location or ring length");
  function canonical(u,v){return u<v?`${u}/${v}`:`${v}/${u}`}
  const base=new Set(c.ring.map(([u,v])=>canonical(u,v)));
  const label=[0,c.distance,...Array.from({length:16},(_,i)=>i).filter(i=>i!==0&&i!==c.distance)];
  for(let i=0;i<16;i++){if(!base.has(canonical(label.indexOf(i),label.indexOf((i+1)%16))))throw Error("initial ring differs")}
  const edgeSets=c.rows.map(row=>new Set([...base,...row.chords.map(([u,v])=>canonical(u,v))]));
  const stats={rows:c.rows.length,edgesChecked:0,cycles4:0,cycles8:0,earlier:0};
  c.rows.forEach((row,i)=>{
    if(row.pivot<0||row.pivot>=16||row.seen.length>=(row.pivot<2?2:3)||row.actions.length!==16)throw Error("invalid row quota");
    for(let j=0;j<16;j++){
      if(j===row.pivot||row.seen.includes(j))continue;
      const added=new Set(edgeSets[i]);added.add(canonical(row.pivot,j));
      const action=row.actions[j];stats.edgesChecked++;
      if(Number.isInteger(action)){
        if(action<0||action>=i||[...edgeSets[action]].some(e=>!added.has(e)))throw Error("invalid recursive branch");
        stats.earlier++;
      }else{
        if(!Array.isArray(action)||![4,8].includes(action.length)||new Set(action).size!==action.length||
            action[0]!==row.pivot||action.at(-1)!==j)throw Error("invalid closing witness");
        for(let p=0;p<action.length;p++){let u=action[p],v=action[(p+1)%action.length];if(u<0||u>=16||!added.has(canonical(u,v)))throw Error("missing cycle edge")}
        stats["cycles"+action.length]++;
      }
    }
  });
  if(c.rows[c.root].chords.length!==0)throw Error("root needs additional edges");
  return stats;
}

function renderRingCertificate(c) {
  const prefix="Arc"+c.distance;
  const list=xs=>"["+xs.join(", ")+"]",pair=([u,v])=>"("+u+", "+v+")";
  let code="import ShortRow\n\nnamespace W402.ShortCycleBound."+prefix+"\n\nopen SimpleGraph\n\n";
  code+="def rootEdges : EdgeList := "+list(c.ring.map(pair))+"\n\n";
  const leafSize=24, pages=Math.ceil(c.rows.length/leafSize);
  function action(a,u,j) {
    if(a===null)return ".ring 0 0 []";
    if(typeof a==="number")return ".previous "+a;
    return ".ring "+u+" "+j+" "+list(a);
  }
  for(let page=0;page<pages;page++){
    code+="private def block"+page+" : ℕ → SearchRow\n";
    c.rows.slice(page*leafSize,(page+1)*leafSize).forEach((r,index)=>{
      const edges=r.chords.length?list(r.chords.map(pair))+" ++ rootEdges":"rootEdges";
      code+="  | "+index+" => ⟨16, "+edges+", "+r.pivot+", "+list(r.seen)+",\n      "+list(r.actions.map((a,j)=>action(a,r.pivot,j)))+"⟩\n";
    });
    code+="  | _ => default\n\n";
  }
  code+="private def table (i : ℕ) : SearchRow :=\n  match i/"+leafSize+" with\n";
  for(let page=0;page<pages;page++) code+="  | "+page+" => block"+page+" (i%"+leafSize+")\n";
  code+="  | _ => default\n\n";
  const chunk=8,total=Math.ceil(c.rows.length/chunk);
  for(let i=0;i<total;i++){
    const start=i*chunk,len=Math.min(chunk,c.rows.length-start);
    code+="set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\nprivate theorem page"+i+
      " : ∀ j : Fin "+len+", shortRowValid table 16 ("+start+"+j.val) = true := by decide +kernel\n\n";
  }
  code+=`private theorem append {a l r : ℕ}
    (left : ∀ j : Fin l, shortRowValid table 16 (a+j.val) = true)
    (right : ∀ j : Fin r, shortRowValid table 16 ((a+l)+j.val) = true) :
    ∀ j : Fin (l+r), shortRowValid table 16 (a+j.val) = true := by
  intro j
  by_cases low : j.val < l
  · exact left ⟨j.val, low⟩
  · have inside : j.val-l < r := by have := j.isLt; omega
    have step := right ⟨j.val-l, inside⟩
    change shortRowValid table 16 ((a+l)+(j.val-l)) = true at step
    rwa [show (a+l)+(j.val-l)=a+j.val by omega] at step

`;
  function join(lo,hi){if(hi-lo===1)return "page"+lo;const mid=(lo+hi)>>1;return "(append "+join(lo,mid)+" "+join(mid,hi)+")"}
  code+="private theorem checked (i : Fin "+c.rows.length+") : shortRowValid table 16 i = true := by\n  simpa only [Nat.zero_add] using "+join(0,total)+" i\n\n";
  code+=`theorem exclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (cap : Fintype.card V ≤ 16) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) {xs : List V}
    (placement : Placement G a b xs 16 rootEdges) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  by_contra none
  have noFour : ¬ cycleGraph 4 ⊑ G := fun h => none (Or.inl h)
  have noEight : ¬ cycleGraph 8 ⊑ G := fun h => none (Or.inr h)
  exact short_row_sound G floor ordinary cap table ${c.rows.length} checked noFour noEight ${c.root}
    (by decide) xs placement

end W402.ShortCycleBound.${prefix}

#print axioms W402.ShortCycleBound.${prefix}.exclude
`;
  return code;
}

const destination = process.argv[2];
if (!destination) throw Error("usage: node sixteen_cycle_rows.mjs OUTPUT_DIRECTORY");
mkdirSync(destination, {recursive:true});
const records=[];
for (let distance=1; distance<=8; distance++) {
  const certificate=ringSixteenCertificate(distance);
  const proof=renderRingCertificate(certificate);
  const stats=verifyRootCertificate(certificate);
  const raw=Buffer.from(proof,"utf8");
  const digest=createHash("sha256").update(raw).digest("hex");
  writeFileSync(join(destination,"Arc"+distance+".lean"),raw);
  records.push({arc:distance,...stats,bytes:raw.length,sha256:digest});
}
writeFileSync(join(destination,"generated.json"),JSON.stringify(records,null,2)+"\n");
