import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {createHash} from "node:crypto";
import {dirname, join, resolve} from "node:path";
import {createRequire} from "node:module";
import {fileURLToPath} from "node:url";

function locateWindows(reader,groups,endpoints,ar,targets) {
  const endAt=record=>record.preorder+(record.rows??record.subtree_rows);
  const outer=groups.find(q=>q.preorder===217267);
  if(!outer||outer.subtree_rows!==152084)throw Error("Unknown outer prime383 root");
  const wanted=new Set(targets.flatMap(t=>[t.preorder,endAt(t)]));
  const eligible=groups.filter(q=>q.subtree_rows<outer.subtree_rows&&q.preorder>=outer.preorder&&endAt(q)<=endAt(outer)).sort((a,b)=>b.subtree_rows-a.subtree_rows);
  const inside=new Map();for(const g of eligible)if(!inside.has(g.preorder))inside.set(g.preorder,g);
  const byStart=new Map(targets.map((t,i)=>[t.preorder,i]));
  const found=targets.map(t=>({state:t.state,preorder:t.preorder,rows:t.rows}));
  let pos=outer.preorder,direct=0,jumps=0;
  const set=p=>{[reader.bit,reader.byte,reader.index,reader.next]=p};
  set(endpoints.get(outer.id).before);
  function bookmark(){
    for(let i=0;i<targets.length;i++)if(pos===endAt(targets[i]))found[i].after=reader.position();
  }
  function walk(st,prior,native){
    bookmark();
    if(byStart.has(pos)){
      const i=byStart.get(pos);
      if(JSON.stringify(st)!==JSON.stringify(targets[i].state))throw Error("Target identity mismatch");
      Object.assign(found[i],{before:reader.position(),native_xs:native.map(String),prior});
    }
    const g=inside.get(pos);
    if(g&&![...wanted].some(i=>pos<i&&i<endAt(g))){
      const e=endpoints.get(g.id);
      if(JSON.stringify(e.before)!==JSON.stringify(reader.position())||JSON.stringify(g.state)!==JSON.stringify(st)||String(native)!==String(g.native_xs))throw Error("Discontinuous archive cut");
      pos=endAt(g);set(e.after);jumps++;return;
    }
    ++pos;direct++;
    const w=reader.step(st,prior);
    const nativeChildren=w.terminal?[]:ar.successor(BigInt(st.b),BigInt(st.D),native,BigInt(w.z));
    const byPrime=new Map(nativeChildren.map(([q,d,xs])=>[String(q),[d,xs]]));
    for(const c of w.children){
      const x=byPrime.get(String(c.b));
      if(!x||String(x[0])!==String(c.D))throw Error("Mismatched original edge");
      walk(c,w.z,x[1]);
    }
  }
  walk(outer.state,outer.parentZ,outer.native_xs.map(BigInt));bookmark();
  if(pos!==endAt(outer)||JSON.stringify(reader.position())!==JSON.stringify(endpoints.get(outer.id).after)||found.some(v=>!v.after||!v.before))throw Error("Incomplete prime383 branch replay");
  return {found,direct,jumps};
}

function splitRun(reader,ar,window,limit) {
  [reader.bit,reader.byte,reader.index,reader.next]=window.before;
  let preorder=window.preorder,priced=0,terminals=0,edges=0;
  const cuts=[],factors=new Set();
  const add=part=>{const i=cuts.length;cuts.push(part);for(const x of part.xs)factors.add(x);return i};
  function walk(state,prior,xs){
    const begin=reader.position(),at=preorder++,w=reader.step(state,prior);
    if(state.level<1||state.c!==0)throw Error("Invalid zero state");
    let size=1,deps=[];
    if(w.terminal){
      if(w.children.length||6n*xs.reduce((a,b)=>a*b,1n)>BigInt(state.D))throw Error("Invalid terminal");
      terminals++;
    }else{
      const wmap=new Map(state.X.map((x,i)=>[String(x),BigInt(w.costs[i])]));
      const fail=ar.price(BigInt(state.b),BigInt(state.D),xs,BigInt(w.z),BigInt(w.H),BigInt(w.scale),xs.map(x=>wmap.get(String(x))));
      if(fail)throw Error("Rejected explicit price at original preorder "+at+": "+fail);
      const succ=ar.successor(BigInt(state.b),BigInt(state.D),xs,BigInt(w.z));
      const map=new Map(succ.map(([b,D,x])=>[String(b),[D,x]]));
      if(map.size!==w.children.length)throw Error("Wrong degree");
      const children=w.children.map(child=>{
        const t=map.get(String(child.b));
        if(!t||String(t[0])!==String(child.D)||child.level!==state.level-1||t[1].map(String).sort().join()!==child.X.map(String).sort().join())throw Error("Wrong zero successor");
        return walk(child,w.z,t[1]);
      });
      while(1+children.reduce((n,c)=>n+c.size,0)>limit){
        let j=0;
        for(let k=1;k<children.length;k++)if(children[k].size>children[j].size)j=k;
        const child=children[j];if(!child.size)throw Error("Invalid cut partition");
        const id=add(child);children[j]={size:0,deps:[id]};
      }
      deps=children.flatMap(c=>c.deps);size+=children.reduce((n,c)=>n+c.size,0);
      priced++;edges+=succ.length;
    }
    return {level:state.level,b:String(state.b),D:String(state.D),xs:xs.map(String),prior:String(prior),before:begin,after:reader.position(),preorder:at,subtree_rows:preorder-at,size,deps};
  }
  const root=walk(window.state,window.prior,window.native_xs.map(BigInt));add(root);
  if(preorder!==window.preorder+window.rows||JSON.stringify(root.after)!==JSON.stringify(window.after)||edges!==window.rows-1||cuts.reduce((n,c)=>n+c.size,0)!==window.rows||cuts.some(c=>c.size>limit))throw Error("Incomplete partition or final cursor");
  return {cuts,factors:[...factors].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1),stats:{nodes:window.rows,priced,terminal:terminals,edges,checked_chunks:cuts.length,max_local_nodes:Math.max(...cuts.map(x=>x.size)),bounded_nodes:limit,integer_checks:ar.metrics}};
}

function renderStream(original,bytes,meta,part,window,parent,child) {
  function interval(start,finish) {
    const i=original.indexOf(start),j=original.indexOf(finish,i+start.length);
    if(i<0||j<=i)throw Error("Missing source boundary "+start);
    return original.slice(i,j);
  }
  const module="R_"+parent.replaceAll(".","_");
  const declarations=original.slice(0,original.indexOf("/- Positive-row arithmetic")).replace(/^import OMAReductions\.\S+/,"import OMAReductions."+module)+
    interval("/- The local certificate relation","/- Executable positive-three rows")+
    interval("/- Compose independently verified chunks","/- State-dependent certificate")+
    interval("/- Recover the cutoff after the requested number","/- Check a mixed positive-three/zero-three")+
    interval("namespace MathFleet.W114.Forest47","private abbrev positivePrices")+"end MathFleet.W114.Forest47\n";
  function wordTree(data,lo,hi){
    const words=[];
    for(let i=0;i<data.length;i+=512) {
      const live=i<=hi+1&&i+512>=lo;
      let n=0n;
      if(live)for(let j=Math.min(data.length,i+512)-1;j>=i;j--)n=(n<<8n)+BigInt(data[j]);
      words.push(n);
    }
    function build(indices){
      if(indices.every(i=>words[i]===0n))return "(W 0)";
      if(indices.length===1)return "(W 0x"+words[indices[0]].toString(16)+")";
      return "(B "+build(indices.filter((_,k)=>k%2===0))+" "+build(indices.filter((_,k)=>k%2===1))+")";
    }
    return build(words.map((_,i)=>i));
  }
  const cut=wordTree(bytes.cut,Math.floor(window.before[0]/8),Math.ceil(window.after[0]/8));
  const sparse=wordTree(bytes.sparse,window.before[1],window.after[1]);
  const packet="private abbrev B := Bytes.branch\nprivate abbrev W := Bytes.word\n\nprivate def packet : Packet :=\n  ⟨"+cut+","+sparse+","+meta.sparse_bytes+",⟨["+meta.counts+"],#["+meta.symbols+"]⟩⟩\n\n";
  const decoder=interval("private def readNat (s : ℕ)","private structure Z where").replace("private def decode (i : ℕ) : Spec :=\n  let s := (encoded[i]?).getD 0","private def decode (s : ℕ) : Spec :=");
  if(decoder.includes("(encoded["))throw Error("Unused dictionary lookup still present");
  const helper=[
    "private def state (p : Spec) : MathFleet.W114.ZeroThree.State :=",
    "  (p.root.level,p.root.lower,p.root.scale,p.root.factors)","",
    "private def C (code : ℕ) (cuts : List ZeroCut)",
    "    (ok : (runZero (state (decode code)) cuts packet (decode code).prior (decode code).before).1 = true := by",
    "      set_option maxRecDepth 32768 in",
    "        set_option maxHeartbeats 120000000 in decide +kernel) : ZeroCut :=",
    "  ⟨⟨state (decode code), verifyZeroChunk _ cuts packet (decode code).prior (decode code).before ok⟩, (decode code).after⟩",""
  ].join("\n");
  const factors=part.factors,ids=new Map(factors.map((x,i)=>[x,i]));
  const encodeNumbers=values=>{
    const bs=[];
    for(let v of values){let n=BigInt(v);if(n<0n)throw Error("Negative unsigned input");do{let b=Number(n%128n);n/=128n;bs.push(b+(n?128:0))}while(n)}
    return bs.reverse().map(x=>x.toString(16).padStart(2,"0")).join("").replace(/^0+/,"")||"0";
  };
  const delta=p=>p[3]<0?0:p[3]-p[2]+1;
  const lines=part.cuts.map((c,i)=>{
    const [lo,hi]=[c.before,c.after],pow=BigInt(c.D).toString(2).length-1;
    if((1n<<BigInt(pow))!==BigInt(c.D)||!c.xs.length||BigInt(c.b)!==c.xs.map(BigInt).reduce((a,b)=>a>b?a:b)||c.deps.some(j=>j>=i))throw Error("Invalid compact state");
    const values=[c.level,0,pow,c.xs.length,...c.xs.map(x=>ids.get(x)),c.prior,lo[0],lo[1],lo[2],delta(lo),hi[0]-lo[0],hi[1]-lo[1],hi[2]-lo[2],delta(hi)];
    return "private def a"+i+" := C 0x"+encodeNumbers(values)+" ["+c.deps.map(j=>"a"+j).join(",")+"]";
  });
  const st=window.state,ordered=window.native_xs.join(","),set=st.X.join(","),arg=st.level+" "+st.b+" 0 "+st.D,n=part.cuts.length-1;
  const tail=[
    "theorem witness : MathFleet.W114.HasWitness "+arg+" {"+set+"} := by",
    "  have h : MathFleet.W114.ZeroThree.Valid "+st.level+" "+st.b+" "+st.D+" ["+ordered+"] := a"+n+".certified.proof",
    "  have derived : MathFleet.W114.Derives "+arg+" (["+ordered+"] : List ℕ).toFinset :=",
    "    MathFleet.W114.ZeroThree.derive_of_valid (by decide) (by decide) h",
    "  have e : (["+ordered+"] : List ℕ).toFinset = ({"+set+"} : Finset ℕ) := by decide",
    "  exact e ▸ MathFleet.W114.derives_hasWitness derived",
    "end MathFleet.W406.StreamSubtree","",
    "theorem OMA.solution : OMA."+module+".H"+child+" := by",
    "  change MathFleet.W114.HasWitness "+arg+" {"+set+"}",
    "  exact MathFleet.W406.StreamSubtree.witness",""
  ].join("\n");
  return declarations+"\nnamespace MathFleet.W406.StreamSubtree\nopen MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree\n\n"+packet+"private def factors : Array ℕ := #["+factors+"]\n\n"+decoder+helper+"\n"+lines.join("\n")+"\n\n"+tail;
}

function verifyEncoding(text,window,part,bytes){
  const f=text.split("namespace MathFleet.W406.StreamSubtree")[1];
  const start=f.indexOf("⟨(B ")+1;
  if(!start)throw Error("Missing two packet tries");
  const tokens=f.slice(start,f.indexOf("private def factors")).match(/\(B\b|\(W\b|0x[0-9a-f]+|\b0\b|\)/g);
  let t=0;
  function parse(){const tag=tokens[t++];let n;if(tag==="(W")n=BigInt(tokens[t++]);else if(tag==="(B")n=[parse(),parse()];else throw Error("Unexpected trie constructor");if(tokens[t++]!==")")throw Error("Bad trie shape");return n}
  const get=(n,i)=>typeof n==="bigint"?(i?0n:n):get(n[i%2],Math.floor(i/2));
  const tries=[parse(),parse()];
  const used=[];
  for(const [j,data] of [bytes.cut,bytes.sparse].entries()){
    const l=j?window.before[1]:Math.floor(window.before[0]/8),h=j?window.after[1]:Math.ceil(window.after[0]/8);
    for(let i=l;i<h;i++){const word=get(tries[j],Math.floor(i/512));if(Number((word>>BigInt(8*(i%512)))&255n)!==data[i])throw Error("Changed required packet byte "+i)}
    used.push(h-l);
  }
  const factorSet=f.match(/private def factors : Array ℕ := #\[([^\]]*)\]/)[1].split(",");
  const rows=[...f.matchAll(/^private def a(\d+) := C 0x([0-9a-f]+) \[([^\]]*)\]$/gm)];
  if(rows.length!==part.cuts.length)throw Error("Missing typed cut source");
  rows.forEach((m,i)=>{
    const s=part.cuts[i];let code=BigInt("0x"+m[2]);
    function read(){let n=0n,scale=1n;for(let k=0;k<32;k++){const b=code%256n;code/=256n;n+=(b%128n)*scale;if(b<128n)return n;scale*=128n}throw Error("Overlong unsigned integer")}
    const l=read(),c=read(),D=1n<<read(),len=Number(read());
    const xs=Array.from({length:len},()=>factorSet[Number(read())]),prior=read(),b=Number(read()),o=Number(read()),ix=Number(read()),d0=Number(read()),db=Number(read()),dB=Number(read()),dt=Number(read()),dn=Number(read());
    const before=[b,o,ix,d0?ix+d0-1:-1],after=[b+db,o+dB,ix+dt,dn?ix+dt+dn-1:-1];
    const deps=m[3]?m[3].split(",").map(a=>Number(a.slice(1))):[];
    if(Number(m[1])!==i||code||Number(l)!==s.level||c!==0n||String(D)!==s.D||xs.join()!==s.xs.join()||String(prior)!==s.prior||before.join()!==s.before.join()||after.join()!==s.after.join()||deps.join()!==s.deps.join())throw Error("State/cursor encoding mismatch at "+i);
  });
  return {required_cut_bytes:used[0],required_sparse_bytes:used[1],typed_state_records:rows.length,terminal_cut:rows.length-1};
}

const dir=dirname(fileURLToPath(import.meta.url));
const positive=resolve(dir,"../../..");
const numerical=resolve(positive,"../../w114/runs/20261205-erdos1052-43-certificate/numerical");
const require=createRequire(import.meta.url);
const {DegreeReader}=require(join(numerical,"47-degree-replay.cjs"));
const verifier=require(join(positive,"../zero/direct/verify_847.cjs"));
function checked(path,hash){
  const data=readFileSync(path);
  if(createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex")!==hash)throw Error("Changed "+path);
  return data.toString("utf8");
}
const family=JSON.parse(checked(join(dir,"certificate.json"),"afc44e92d0bafc43465a6450763048797b003213"));
const target=family.receiver_target;
const suffix=".R1.H1.R1.H1.R1.H3.R1.H1.R1";
if(!target.endsWith(suffix))throw Error("Unexpected registered prime-383 route");
const root43=target.slice(0,-suffix.length);
const full=checked(join(positive,"compact-release/proofs",root43+".lean"),"1b3985e50498631e397e37f39416d84b1b78d6ef");
const src=checked(join(numerical,"47-degree-v2.lean"),"55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6");
const meta=JSON.parse(checked(join(numerical,"47-degree-v2-cursors.json"),"69d229c8f7c0189e87e45cc70ee1249000dfc985"));
const {chunks}=JSON.parse(checked(join(numerical,"47-global-cuts.json"),"1b9fa242f6ceac0e92c1567ad833284a137cf4d8"));
const endpoints=new Map(meta.cut_start_end.map(([id,before,after])=>[id,{before,after}]));
const reader=new DegreeReader(src,meta);
const windows=locateWindows(reader,chunks,endpoints,verifier.arithmetic(full),family.retained_hypotheses);
const isRoot=process.argv[2]==="--root";
const outputArgument=process.argv[isRoot?3:2];
const out=outputArgument||join(dir,isRoot?"../direct/proofs":"proofs");
mkdirSync(out,{recursive:true});
const jobs=isRoot?[]:[2,4].map(child=>({w:windows.found[child-1],limit:64,parent:target,child}));
if(isRoot){
  const g=chunks.find(x=>x.preorder===217267);
  if(!g||g.subtree_rows!==152084||!target.endsWith(".H1.R1"))throw Error("Wrong prime-383 root");
  const {before,after}=endpoints.get(g.id);
  jobs.push({w:{state:g.state,preorder:g.preorder,rows:g.subtree_rows,native_xs:g.native_xs.map(String),prior:g.parentZ,before,after},limit:80,parent:target.slice(0,-".H1.R1".length),child:1});
}
for(const {w,limit,parent,child} of jobs){
  const partition=splitRun(reader,verifier.arithmetic(full),w,limit);
  const proof=renderStream(full,reader,meta,partition,w,parent,child);
  const codec=verifyEncoding(proof,w,partition,reader),bytes=Buffer.byteLength(proof);
  if(bytes>524288)throw Error("Canonical source limit exceeded");
  writeFileSync(join(out,parent+".H"+child+".lean"),proof);
  console.log(JSON.stringify({parent,child,bytes,sha256:createHash("sha256").update(proof).digest("hex"),codec,stats:partition.stats}));
}
