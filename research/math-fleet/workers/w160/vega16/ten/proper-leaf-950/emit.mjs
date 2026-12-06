import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";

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
    if(node && node.replacedBySignedChart === true) return ["W160FineConic"+sid+".rootWeights", "W160Hole"+sid+".sparse_root"];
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


function emitRoot(plan, polytope, triangulation, group, maxLeaves=6) {
 const n=plan.root,order=Object.keys(plan.matrices).sort((a,b)=>a.localeCompare(b,"en",{numeric:true})),N=order.length;
 const base="W160C"+n, ns="W160Conic"+n,files={}, build=[];
 const array=x=>"#["+x.join(", ")+"]",packed=id=>array(triangulation.simplices[id].map(j=>polytope.vertices[j].reduce((s,v,k)=>s+(BigInt(v*256)<<BigInt(k*14)),0n).toString()));
 const chartModule=base+"Charts",header="namespace "+ns+"\nopen W160TenPacket W160TenMeaning W160TenCover W160TenCones\nopen scoped BigOperators\nset_option maxRecDepth 64000\nset_option maxHeartbeats 0\n\n",foot="\nend "+ns+"\n";
 const imports=[...new Set(order.map(k=>plan.matrices[k].donor))].sort((a,b)=>a-b);
 let s="import TenCones\n"+imports.map(d=>"import Root"+d).join("\n")+"\n\n"+header;
 s+="def rootWeights : Array ℕ := "+packed(n)+"\n\n";
 const acts=[...new Set(order.map(k=>plan.matrices[k].action))];for(const act of acts){s+="private def f"+act+" : V → V := !["+group.automorphisms[act].join(", ")+"]\nprivate def perm"+act+" : V ≃ V where\n  toFun := f"+act+"\n  invFun := f"+act+"\n  left_inv := by intro i; fin_cases i <;> rfl\n  right_inv := by intro i; fin_cases i <;> rfl\n\n";}
 for(const [i,k] of order.entries()){const m=plan.matrices[k];s+="private def source"+i+" : Array ℕ := "+packed(m.donor)+"\nprivate def coeff"+i+" : Array (Array ℤ) := "+array(m.m.map(array))+"\nprivate def chart"+i+" : Chart where\n  source := source"+i+"\n  permutation := perm"+m.action+"\n  denominator := "+m.D+"\n  coefficients := fun i k => (coeff"+i+"[i.val]!)[k.val]!\n\nprivate theorem honest"+i+" : Honest rootWeights chart"+i+" :=\n  ⟨by decide +kernel, by decide +kernel, by decide +kernel, W160TenRoot"+m.donor+".sparse_root⟩\n\n";}
 s+="def charts : Fin "+N+" → Chart := !["+order.map((_,i)=>"chart"+i).join(", ")+"]\n\ntheorem all_honest (i : Fin "+N+") : Honest rootWeights (charts i) := by\n  fin_cases i\n"+order.map((_,i)=>"  · exact honest"+i).join("\n")+"\n\n";
 const rows=[],map=new Map();function index(v){const f=Array(10).fill(0);for(const[j,x]of plan.S.entries())f[x]=v[j];const id=f.join(",");if(!map.has(id)){map.set(id,rows.length);rows.push(f)}return map.get(id);}
 function inspect(t){if(t.c){index(t.c);return inspect(t.yes)+inspect(t.no);}return 1;}inspect(plan.tree);
 for(const [i,r]of rows.entries())s+="def cond"+i+" : Form := linear "+array(r)+"\n";files[chartModule+".lean"]=s+foot;build.push(chartModule);
 const leafCount=new WeakMap();function count(t){let z=t.c?count(t.yes)+count(t.no):1;leafCount.set(t,z);return z;}count(plan.tree);
 function table(t,path){let specs=[];const m=plan.matrices[t.donor+"/"+t.action];for(let k=0;k<10;k++){const dual=t.dual[k]??{denominator:"1",weights:[]};const pairs=dual.weights.filter(([i])=>i>=plan.S.length).map(([i,x])=>[path.length-1-(i-plan.S.length),x]);if(pairs.some(([i])=>i<0||i>=path.length))throw Error("bad path offset");
    for(let p=0;p<10;p++){const val=pairs.reduce((sum,[i,x])=>sum+BigInt(x)*BigInt(rows[path[i].id][p])*BigInt(path[i].neg?-1:1),0n);if(val>BigInt(dual.denominator)*BigInt(m.m[p][k]))throw Error("compiled integer coefficient bound");}
    specs.push("⟨"+dual.denominator+", ["+pairs.map(([j,x])=>"("+j+", "+x+")").join(", ")+"]⟩");}return ".leaf "+order.indexOf(t.donor+"/"+t.action)+" (fun k => ("+array(specs)+" : Array Dual)[k.val]!)";}
 function negative(i){return "(fun i => -(cond"+i+" i))";}function pathExpr(p){return "["+p.map(q=>q.neg?negative(q.id):"cond"+q.id).join(", ")+"]";}
 function term(t,path){if(!t.c)return table(t,path);const i=index(t.c);return ".split cond"+i+" ("+term(t.yes,[{id:i,neg:false},...path])+") ("+term(t.no,[{id:i,neg:true},...path])+")";}
 const chunks=[];function split(t,path){if(leafCount.get(t)<=maxLeaves){const i=chunks.length;chunks.push({t,path,i});return {i};}const cond=index(t.c);return{cond,yes:split(t.yes,[{id:cond,neg:false},...path]),no:split(t.no,[{id:cond,neg:true},...path])};}
 const top=split(plan.tree,[]),units=[];const perFile=15;for(let i=0;i<chunks.length;i+=perFile){let name=base+"Part"+Math.floor(i/perFile),part="import "+chartModule+"\n\n"+header;for(const ch of chunks.slice(i,i+perFile)){part+="def subtree"+ch.i+" : Cover "+N+" :=\n  "+term(ch.t,ch.path)+"\n\ntheorem checked"+ch.i+" : validate charts "+pathExpr(ch.path)+" subtree"+ch.i+" = true := by decide +kernel\n\n";}files[name+".lean"]=part+foot;units.push(name);build.push(name);}
 function root(t){return "i" in t?"subtree"+t.i:".split cond"+t.cond+" ("+root(t.yes)+") ("+root(t.no)+")";}
 function proof(t){return "i"in t?"checked"+t.i:"Bool.and_eq_true_iff.mpr ⟨"+proof(t.yes)+", "+proof(t.no)+"⟩";}
 const result="Root"+n;let final=units.map(x=>"import "+x).join("\n")+"\n\n"+header+"private def complete : Cover "+N+" :=\n  "+root(top)+"\n\nprivate theorem checked : validate charts [] complete = true :=\n  "+proof(top)+"\n\nend "+ns+"\n\nnamespace W160TenRoot"+n+"\n\n/-- Every weighting in the original ten-class simplex has a real sparse half. -/\ntheorem sparse_root : W160TenCover.Good "+ns+".rootWeights :=\n  W160TenCones.transport _ _ "+ns+".all_honest "+ns+".complete "+ns+".checked\n\nend W160TenRoot"+n+"\n";files[result+".lean"]=final;build.push(result);return {files,build,donors:imports,chunks:chunks.length,distinct_forms:rows.length};
}

function generateFine(cert,poly,tri,actions,trees,makeRoot,emitRoot){
 const n=cert.source,syntheticRoot=2000+n,files={},order=[],whole=new Set(),options={},properList=new Map(),freshT=tri.simplices.slice(),freshP=poly.vertices.slice(),vertices=r=>tri.simplices[r].map(i=>poly.vertices[i].map(v=>v*256));
 function descend(tree,points,path){for(const c of path){const side=Number(c),[i,j]=tree.edge,k=side===0?j:i,mid=points[i].map((v,l)=>(v+points[j][l])/2);
 if(!mid.every(Number.isSafeInteger))throw Error("midpoint");points=points.slice();points[k]=mid;tree=tree.children[side];}return {tree,points};}
 function addCell(id,points){freshT[id]=points.map(v=>{const k=freshP.length;freshP.push(v.map(x=>x/256));return k;});}
 const hole=descend(trees[n],vertices(n),cert.hole);addCell(syntheticRoot,hole.points);
 const keyMap={},matrices={};let properID=100000;
 for(const [i,m] of Object.entries(cert.matrices)){let id=m.donor;
 if(m.path!==null){const tag=id+"/"+m.path;let p=properList.get(tag);if(!p){const w=descend(trees[id],vertices(id),m.path);if(!w.tree.policies)throw Error("positive donor leaf");const internal=properID++,name="Proper"+id+"_"+m.path,ns="W160"+name;
 const out=makeRoot(internal,w.tree,w.points,poly.graphs.find(q=>q.key===poly.target).edges);
 const correct=out.source.replaceAll("W160TenRoot"+internal,ns);files[name+".lean"]=correct;order.push(name);properList.set(tag,p={internal,name,ns});
 addCell(internal,w.points);}id=p.internal;}else{whole.add(id);}
 const key=id+"/"+m.action;keyMap[i]=key;matrices[key]={donor:id,action:m.action,D:m.D,m:m.m};}
 function tree(t){if(t.c)return{c:t.c,yes:tree(t.yes),no:tree(t.no)};const m=matrices[keyMap[t.index]],dual={};
 for(const [j,f] of Object.entries(t.duals))dual[j]={denominator:f.d,weights:f.path.map(([i,w])=>[i+10,w])};
 return{donor:m.donor,action:m.action,dual};}
 const lean=emitRoot({root:syntheticRoot,S:[0,1,2,3,4,5,6,7,8,9],tree:tree(cert.tree),matrices},{vertices:freshP},{simplices:freshT},actions);
 function rename(src){let text=src.replaceAll("W160Conic"+syntheticRoot,"W160FineConic"+n).replaceAll("W160C"+syntheticRoot,"W160Fine"+n).replaceAll("W160TenRoot"+syntheticRoot,"W160Hole"+n);
 for(const entry of properList.values())text=text.replaceAll("W160TenRoot"+entry.internal,entry.ns).replaceAll("import Root"+entry.internal+"\n","import "+entry.name+"\n");return text;}
 for(const name of lean.build){const nm=name==="Root"+syntheticRoot?"PartialHole"+n:rename(name);
 files[nm+".lean"]=rename(lean.files[name+".lean"]);order.push(nm);}
 function replaceHole(tree,path){if(path===cert.hole)return{replacedBySignedChart:true};if(tree.children)return {...tree,children:tree.children.map((t,i)=>replaceHole(t,path+String(i)))};return tree;}
 const out=makeRoot(n,replaceHole(trees[n],""),vertices(n),poly.graphs.find(q=>q.key===poly.target).edges);
 files["Root"+n+".lean"]=out.source.replace("import TenCover","import TenCover\nimport PartialHole"+n);
 order.push("Root"+n);return {files,order,whole:[...whole].sort((a,b)=>a-b),proper:[...properList.keys()].sort()};}

const dir=path.dirname(fileURLToPath(import.meta.url));
const [rootText,geometryPath,output]=process.argv.slice(2),root=Number(rootText);
if(![136,159,529,662].includes(root)||String(root)!==rootText||!output)throw Error("usage: node emit.mjs ROOT GEOMETRY_DIRECTORY OUTPUT_DIRECTORY");
const read=(dir,name)=>JSON.parse(fs.readFileSync(path.join(dir,name),"utf8"));
const expected=read(dir,"native-inputs.json")[rootText];
const independent=JSON.parse(execFileSync(process.execPath,[path.join(dir,"replay-951.mjs")],{encoding:"utf8"}))[rootText];
const poly=read(geometryPath,"polytope.json"),tri=read(geometryPath,"triangulation.json"),group=read(geometryPath,"symmetry-cover.json");
const trees={};for(const n of [root,629]){
 const raw=fs.readFileSync(path.join(geometryPath,"hosted-regions","root-"+n+".json"),"utf8");
 Object.assign(trees,JSON.parse(raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3')));
}
const packet=read(dir,"root-"+root+".json");
const p=generateFine(packet,poly,tri,group,trees,makeRoot,emitRoot);
if(JSON.stringify(p.order)!==JSON.stringify(expected.order)||JSON.stringify(p.whole)!==JSON.stringify(expected.donors)||JSON.stringify(p.proper)!==JSON.stringify(expected.proper))throw Error("module order or donor identity");
fs.mkdirSync(output);for(const [name,source] of Object.entries(p.files)){
 const raw=Buffer.from(source),git=createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex"),sha=createHash("sha256").update(raw).digest("hex"),expect=expected.sources[name];
 if(!expect||expect.bytes!==raw.length||expect.sha256!==sha||expect.git_blob!==git)throw Error("generated-source mismatch "+name);
 fs.writeFileSync(path.join(output,name),raw);
}
console.log(JSON.stringify({root,independent,modules:p.order,whole_donors:p.whole,proper_donors:p.proper}));
