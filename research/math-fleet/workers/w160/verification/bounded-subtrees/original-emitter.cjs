/* Emit the exact weighted-continuum theorem for a complete ten-class simplex.
 * Policy masses are decimal integers and are never converted to floating point. */
const fs = require('node:fs');
const path = require('node:path');

function parsePacket(raw){return JSON.parse(raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'))}

function makeRoot(sid,tree,points,edges){
  const scale=15360;
  const halves=[], indices=new Map(), leaves=[], cells=[];
  function pack(vector,bits){
    const limit=1<<bits;
    if(vector.some(x=>!Number.isSafeInteger(x)||x<0||x>=limit))throw Error("invalid packed coordinate");
    return vector.reduce((n,x,j)=>n+(BigInt(x)<<BigInt(bits*j)),0n).toString();
  }
  function halfIndex(v,word){
    if(!Number.isSafeInteger(word)||word<0||word>=10240)throw Error("invalid endpoint selector");
    const mask=word%1024, pivot=Math.floor(word/1024);
    if(mask>>pivot&1)throw Error("pivot already saturated");
    const h=v.map((x,j)=>(mask>>j&1)?x:0);
    h[pivot]=scale/2-h.reduce((s,x)=>s+x,0);
    if(h.some((x,j)=>x<0||x>v[j]))throw Error("selector exceeds capacity");
    const key=pack(h,14);
    if(!indices.has(key)){
      const ne=Array(10).fill(0);
      for(const [i,j] of edges){ne[i]+=h[j];ne[j]+=h[i]}
      indices.set(key,halves.length);
      halves.push([key,pack(ne,14)]);
    }
    return indices.get(key);
  }
  function row(vs){return "#["+vs.map(v=>pack(v,14)).join(", ")+"]"}
  function visit(vs,node){
    if(Array.isArray(node.policies)){
      if(!node.policies.length)throw Error("empty policy bank");
      const policies=node.policies.map(([mass,codes])=>{
        if(BigInt(mass)<=0n||codes.length!==10)throw Error("invalid policy");
        return [BigInt(mass).toString(),pack(codes.map((word,i)=>halfIndex(vs[i],word)),18)];
      });
      const i=leaves.length;
      leaves.push({weights:row(vs),policies});
      return ["weights"+i,"terminal _ _ all_halves leaf"+i];
    }
    if(!Array.isArray(node.children)||node.children.length!==2)throw Error("unresolved leaf");
    const [i,j]=node.edge;
    if(!Number.isInteger(i)||!Number.isInteger(j)||i<0||i>=j||j>=10)throw Error("invalid edge");
    const mid=vs[i].map((n,x)=>(n+vs[j][x])/2);
    if(mid.some(n=>!Number.isInteger(n)))throw Error("unrepresentable midpoint");
    const a=vs.slice(),b=vs.slice();a[j]=mid;b[i]=mid;
    const left=visit(a,node.children[0]),right=visit(b,node.children[1]),k=cells.length;
    cells.push({i,j,left,right,weights:row(vs)});
    return ["cell"+k,"goodCell"+k];
  }
  if(points.length!==10||points.some(v=>v.length!==10||v.some(x=>x<0||!Number.isInteger(x))||v.reduce((a,b)=>a+b)!==scale))throw Error("incorrect simplex");
  const [root,done]=visit(points,tree);
  const tuples=xs=>"["+xs.map(([a,b])=>"("+a+", "+b+")").join(", ")+"]";
  const lines=["import TenCover","","/-! Exact sparse halves on ten-class simplex "+sid+" and all its real barycentric points. -/",
    "namespace W160TenRoot"+sid,"open W160TenPacket W160TenMeaning W160TenCover","",
    "private def halfCatalogue : Array (ℕ × ℕ) := #"+tuples(halves),
    "local instance : Catalogue := ⟨halfCatalogue⟩","",
    "set_option maxRecDepth 64000","set_option maxHeartbeats 0","",
    "private theorem checked_halves : (List.range halfCatalogue.size).all bankOK = true := by decide +kernel",
    "private theorem all_halves (k : ℕ) (hk : k < bank.size) : bankOK k = true :=",
    "  List.all_eq_true.mp checked_halves k (List.mem_range.mpr hk)",""];
  leaves.forEach(({weights,policies},i)=>lines.push(
    "def weights"+i+" : Array ℕ := "+weights,
    "private def policies"+i+" : List (ℕ × ℕ) := "+tuples(policies),
    "private theorem leaf"+i+" : leafOK weights"+i+" policies"+i+" = true := by decide +kernel",""));
  cells.forEach(({i,j,left,right,weights},k)=>lines.push(
    "def cell"+k+" : Array ℕ := "+weights,
    "private theorem goodCell"+k+" : Good cell"+k+" :=",
    "  glue _ "+left[0]+" "+right[0]+" "+j+" "+i+" (by decide) (by decide +kernel)",
    "    (by decide +kernel) ("+left[1]+") ("+right[1]+")",""));
  lines.push("theorem sparse_root : Good "+root+" := "+done,"","end W160TenRoot"+sid,"");
  return {source:lines.join("\n"),halves:halves.length,leaves:leaves.length,internal:cells.length};
}

if (require.main === module) {
  const [packetFile, simplexText, destination] = process.argv.slice(2);
  if (!destination || !/^(0|[1-9][0-9]*)$/.test(simplexText)) {
    throw new Error('usage: node emit.cjs PACKET SIMPLEX OUTPUT.lean');
  }
  const base = path.join(__dirname, '..');
  const poly = JSON.parse(fs.readFileSync(path.join(base,'polytope.json'),'utf8'));
  const tri = JSON.parse(fs.readFileSync(path.join(base,'triangulation.json'),'utf8')).simplices;
  const graph = poly.graphs.find(g => g.key === poly.target);
  const id = Number(simplexText);
  const tree = parsePacket(fs.readFileSync(packetFile,'utf8'))[id];
  if (!tree || !graph || !tri[id] || poly.scale !== 60) throw new Error('missing certified simplex');
  const points = tri[id].map(index => poly.vertices[index].map(n => n * 256));
  const result = makeRoot(id,tree,points,graph.edges);
  fs.writeFileSync(destination,result.source);
  process.stdout.write(JSON.stringify({simplex:id,halves:result.halves,leaves:result.leaves,internal:result.internal})+'\n');
}

module.exports = { parsePacket, makeRoot };
