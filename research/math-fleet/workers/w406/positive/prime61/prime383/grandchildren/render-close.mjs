import {readFileSync, writeFileSync, mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {renderCuts} from '../../rescaled/typed-cuts.mjs';

function decodeTree(reader, arithmetic, record, prior) {
  const stats = {nodes:0, priced:0, terminal:0, edges:0, maxOldBits:0, maxNewBits:0};
  const ceil=(x,y)=>(x+y-1n)/y;
  const key=(b,D,xs)=>[String(b),String(D),...xs.map(String).sort()].join("/");
  const equalPosition=(a,b)=>["bit","byte","index","next"].every(k=>a[k]===b[k]);
  Object.assign(reader,record.begin);
  function walk(state, prior, factors) {
    const st={level:state.level,b:BigInt(state.b),D:BigInt(state.D),xs:factors};
    if (state.c!==0 || state.level<=0) throw Error("Invalid zero-three state");
    const K=6n*factors.reduce((a,b)=>a*b,1n);
    const w=reader.step(state,prior);
    stats.nodes++;
    if (w.terminal) {
      if (K>st.D || w.children.length) throw Error("Invalid terminal");
      stats.terminal++;
      return {st,children:[]};
    }
    const z=BigInt(w.z),H=BigInt(w.H),M=BigInt(w.scale),e=BigInt(w.e);
    const costs=new Map(state.X.map((x,i)=>[String(x),BigInt(w.costs[i])]));
    const weights=factors.map(x=>costs.get(String(x)));
    let err=arithmetic.price(st.b,st.D,factors,z,H,M,weights);
    if(err) throw Error("Original price: "+err);
    const V=3n*((1n<<e)-2n),t=H<6n*z-1n?H:6n*z-1n,T=t>2097153n?t:2097153n,W=1n<<100n;
    const strict=(d,a)=>((V*d+8n*T*d+a.reduce((x,y)=>x+y,0n)*T*V)*W+T*V*d)*K<(K-st.D)*T*V*d*W;
    let d=1n,j=0,rounded;
    while (d<=M) {
      rounded=weights.map(a=>ceil(d*a,M));
      if(strict(d,rounded)) break;
      d*=2n;j++;
    }
    if(d>M) throw Error("No bounded dyadic representation");
    if((err=arithmetic.price(st.b,st.D,factors,z,H,d,rounded))) throw Error("Rounded price: "+err);
    const off=rounded.map(a=>a-ceil(2n*d,H-1n));
    if(off.some(x=>x<0n)) throw Error("Negative price offset");
    const children=arithmetic.successor(st.b,st.D,factors,z);
    if(children.length!==w.children.length) throw Error("Changed original degree");
    const positions=new Map(children.map((s,i)=>[key(...s),i]));
    const ordered=Array.from({length:children.length},()=>null);
    for(const child of w.children) {
      const j=positions.get(key(child.b,child.D,child.X));
      if(j===undefined || ordered[j] || child.level!==state.level-1) throw Error("Changed original successor");
      ordered[j]=walk(child,w.z,children[j][2]);
    }
    if(ordered.includes(null)) throw Error("Missing constructor proof");
    stats.priced++; stats.edges+=children.length;
    stats.maxNewBits=Math.max(stats.maxNewBits,j);
    stats.maxOldBits=Math.max(stats.maxOldBits,M.toString(2).length-1);
    return {st,cert:(ordered.length?".node":".leaf")+" "+z+" "+H+" "+j+" ["+off.join(",")+"]",children:ordered};
  }
  const root=walk(record.state,prior,record.state.X.map(BigInt));
  if(stats.nodes!==record.rows || stats.edges!==record.rows-1 || !equalPosition(reader.position(),record.end)) throw Error("Incomplete original subtree or cursor");
  return {root,stats};
}

function assembleProof(template,section,child,blocks) {
  const expected=section.retained_hypotheses[child-1].state;
  const parent=section.receiver_target;
  const idx=template.indexOf("namespace Boundary4922Chunk00000\n");
  if(idx<0||template.includes("0<m ∧")) throw Error("Incorrect kernel template");
  const source=template.slice(0,idx).replace(/^import OMAReductions\.\S+/,"import OMAReductions.R_"+parent.replaceAll(".","_")).replace("# The exact prime61-113 successor witness","# A zero-three successor in the prime-383 frontier").replace("W406 constructs\nthe adaptive prices and packages the checked boundary with typed cuts.","W406 rounds W114’s original prices with verified integer bounds and\nchecks every successor in this subtree with typed cuts.");
  const S=expected.level+" "+expected.b+" 0 "+expected.D, F=expected.X.join(",");
  const root=blocks.blockName(blocks.blocks.length-1)+".checked.proof";
  return source+blocks.rendered+"\n\nend MathFleet.W406.Certified\n\n"+
    "theorem OMA.solution : OMA.R_"+parent.replaceAll(".","_")+".H"+child+" := by\n"+
    "  change MathFleet.W114.HasWitness "+S+" {"+F+"}\n"+
    "  have certified : MathFleet.W114.ZeroThree.Valid "+expected.level+" "+expected.b+" "+expected.D+" ["+F+"] :=\n"+
    "    MathFleet.W406.Certified."+root+"\n"+
    "  have derived : MathFleet.W114.Derives "+S+" (["+F+"] : List ℕ).toFinset :=\n"+
    "    MathFleet.W114.ZeroThree.derive_of_valid (by decide) (by decide) certified\n"+
    "  have factors : (["+F+"] : List ℕ).toFinset = ({"+F+"} : Finset ℕ) := by decide\n"+
    "  exact factors ▸ MathFleet.W114.derives_hasWitness derived\n";
}

const dir=dirname(fileURLToPath(import.meta.url));
const positive=resolve(dir,"../../..");
const original=resolve(positive,"../../w114/runs/20261205-erdos1052-43-certificate/numerical");
const require=createRequire(import.meta.url);
const {Reader}=require(join(original,"47-replay.cjs"));
const verifier=require(join(positive,"../zero/direct/verify_847.cjs"));
function verified(path,expected) {
  const data=readFileSync(path);
  const sha=createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
  if(sha!==expected) throw Error("Unrecognized input "+path);
  return data.toString("utf8");
}
const section=JSON.parse(verified(join(dir,"certificate.json"),"afc44e92d0bafc43465a6450763048797b003213"));
const route=".H3.R1.H1.R1";
if(!section.receiver_target.endsWith(route)) throw Error("Unexpected registered frontier route");
const priorStem=section.receiver_target.slice(0,-route.length);
const template=verified(join(positive,"prime61/rescaled/proofs",priorStem+".H2.lean"),"9ed4ba544abde07465657e57f67f2b29531644fa");
const packet=JSON.parse(verified(join(original,"47-policy.json"),"9c250b5134eac4519d92b26c869b4afc2397b604"));
const output=process.argv[2]||join(dir,"proofs");
mkdirSync(output,{recursive:true});
for(const child of [1,3]) {
  const record=section.retained_hypotheses[child-1], state=record.state;
  const parents=section.rows.filter(row=>row.witness.children?.some(s=>s.level===state.level&&s.b===state.b&&s.c===0&&s.D===state.D&&s.X.join()===state.X.join()));
  if(parents.length!==1) throw Error("Missing the original child predecessor");
  const arithmetic=verifier.arithmetic(template);
  const {root,stats}=decodeTree(new Reader(packet),arithmetic,record,parents[0].witness.z);
  const cuts=renderCuts(root,stats.nodes,24,"Grandchild"+child+"Block");
  const source=assembleProof(template,section,child,cuts);
  const bytes=Buffer.byteLength(source);
  if(bytes>524288) throw Error("The source exceeds the stock file cap");
  writeFileSync(join(output,section.receiver_target+".H"+child+".lean"),source);
  console.log(JSON.stringify({child,bytes,blocks:cuts.blocks.length,stats,arithmetic:arithmetic.metrics,sha256:createHash("sha256").update(source).digest("hex")}));
}
