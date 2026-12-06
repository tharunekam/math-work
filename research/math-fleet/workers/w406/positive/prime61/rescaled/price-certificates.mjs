import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import verifier from '../../../zero/direct/verify_847.cjs';

// W114's existing checker accepts a vector of nonnegative offsets above the
// mandatory price floor. Raising each price to the next multiple of 2^-j
// preserves the floor and every price bound. The strict budget is rechecked
// for each j. Preserve all cuts by matching their full ordered state.
export const rescale = (source,ar,maxNodes)=>{
  const original=[], rootPattern=/namespace Boundary4922Chunk(\d{5})\nprivate def start : State := \((\d+), (\d+), (\d+), \[([^\]]*)\]\)\nprivate def cuts : List VerifiedCut := \[([^\]]*)\]\nset_option maxRecDepth 131072 in\nprivate def tree : Cert := ([\s\S]*?)\nset_option maxRecDepth/g;
  const ceil=(a,b)=>(a+b-1n)/b;
  const metrics={states:0,terminal:0,priced:0,edges:0,old_cut_references:0,max_old_exponent:0,max_new_exponent:0,exponents:{},old_offset_digits:0,new_offset_digits:0};
  const key=s=>[s.level,s.b,s.D,...s.xs].join("/");
  for(const m of source.matchAll(rootPattern)){
    const id=Number(m[1]),start={level:Number(m[2]),b:BigInt(m[3]),D:BigInt(m[4]),xs:m[5].split(",").map(BigInt)};
    const cuts=[...m[6].matchAll(/Boundary4922Chunk(\d+)\.checked/g)].map(x=>Number(x[1]));
    const tokens=m[7].match(/\.(?:node|leaf|base|cut)|\d+|[\[\],]/g);
    if(tokens.join("")!==m[7].replace(/\s/g,""))throw Error("Unexpected certificate syntax");
    let at=0;
    const take=expect=>{if(tokens[at++]!==expect)throw Error("Unexpected certificate token "+String(expect));};
    function walk(st){
      const tag=tokens[at++];
      if(tag===".cut"){
        const referenced=original[cuts[Number(tokens[at++])]];
        if(!referenced||key(referenced.st)!==key(st))throw Error("Broken original cut");
        metrics.old_cut_references++;
        return referenced;
      }
      metrics.states++;
      const K=6n*st.xs.reduce((r,x)=>r*x,1n);
      if(st.level<1)throw Error("Zero witness depth");
      if(tag===".base"){
        if(K>st.D)throw Error("Invalid terminal");
        metrics.terminal++;
        return {st,children:[]};
      }
      if(tag!==".leaf"&&tag!==".node")throw Error("Unexpected original node");
      metrics.priced++;
      const z=BigInt(tokens[at++]),H=BigInt(tokens[at++]),bits=Number(tokens[at++]),M=1n<<BigInt(bits);
      take("[");const off=[];
      while(tokens[at]!=="]"){
        if(off.length)take(",");
        off.push(BigInt(tokens[at++]));
      }
      take("]");
      const originalPrices=off.map(d=>d+ceil(2n*M,H-1n));
      let failure=ar.price(st.b,st.D,st.xs,z,H,M,originalPrices);
      if(failure)throw Error("Original price: "+failure);
      const e=z<=127n?7n:z<=8191n?13n:z<=131071n?17n:z<=524287n?19n:z<=2147483647n?31n:z<=2305843009213693951n?61n:89n;
      const V=3n*((1n<<e)-2n),t=H<6n*z-1n?H:6n*z-1n,T=t>2097153n?t:2097153n,W=1n<<100n;
      const strict=(den,weights)=>( (V*den+8n*T*den+weights.reduce((a,b)=>a+b,0n)*T*V)*W+T*V*den)*K < (K-st.D)*T*V*den*W;
      let exponent=0,weights,den;
      for(;exponent<=bits;exponent++){
        den=1n<<BigInt(exponent);
        weights=originalPrices.map(a=>ceil(a*den,M));
        if(strict(den,weights))break;
      }
      if(exponent>bits)throw Error("No exact dyadic rescaling");
      failure=ar.price(st.b,st.D,st.xs,z,H,den,weights);
      if(failure)throw Error("Rescaled price: "+failure);
      const offNew=weights.map(a=>a-ceil(2n*den,H-1n));
      if(offNew.some(a=>a<0n))throw Error("Negative offset");
      metrics.max_old_exponent=Math.max(metrics.max_old_exponent,bits);
      metrics.max_new_exponent=Math.max(metrics.max_new_exponent,exponent);
      metrics.exponents[exponent]=(metrics.exponents[exponent]??0)+1;
      metrics.old_offset_digits+=off.reduce((a,x)=>a+x.toString().length,0);
      metrics.new_offset_digits+=offNew.reduce((a,x)=>a+x.toString().length,0);
      const children=ar.successor(st.b,st.D,st.xs,z);
      metrics.edges+=children.length;
      const node={st,cert:(children.length?".node":".leaf")+" "+z+" "+H+" "+exponent+" ["+offNew.join(",")+"]",children:[]};
      if(tag===".node"){
        take("[");
        for(const [i,[b,D,xs]] of children.entries()){
          if(i)take(",");
          node.children.push(walk({level:st.level-1,b,D,xs}));
        }
        take("]");
      }else if(children.length)throw Error("Original leaf has successors");
      return node;
    }
    if(id!==original.length)throw Error("Out-of-order original chunk");
    original.push(walk(start));
    if(at!==tokens.length)throw Error("Trailing original certificate tokens");
  }
  if(original.length!==7||metrics.states!==677||metrics.edges!==676||metrics.priced!==534||metrics.old_cut_references!==6)throw Error("Wrong native root graph");
  const blocks=[];
  const close=s=>{const id=blocks.length;blocks.push(s);return id};
  function split(node){
    if(!node.cert)return {st:node.st,count:1,cuts:[],tree:".base"};
    if(!node.children.length)return {st:node.st,count:1,cuts:[],tree:node.cert};
    let branches=node.children.map(split);
    while(1+branches.reduce((a,t)=>a+t.count,0)>maxNodes){
      const sorted=branches.map((q,i)=>({i,size:q.count})).filter(x=>x.size>0).sort((a,b)=>b.size-a.size);
      if(!sorted.length)throw Error("Split cannot progress");
      const idx=sorted[0].i,branch=branches[idx],num=close(branch);
      branches[idx]={st:branch.st,count:0,cuts:[num],tree:"@"+num+"@"};
    }
    const cuts=[...new Set(branches.flatMap(t=>t.cuts))];
    return {st:node.st,count:1+branches.reduce((a,t)=>a+t.count,0),cuts,tree:node.cert+" ["+branches.map(t=>t.tree).join(",\n  ")+"]"};
  }
  close(split(original.at(-1)));
  if(blocks.reduce((v,x)=>v+x.count,0)!==677||blocks.some(x=>x.count>maxNodes))throw Error("Incomplete partition");
  const blockName=i=>"Boundary4922Chunk"+String(i).padStart(5,"0");
  function render(b,i){
    const st=b.st,name=blockName(i);
    const cert=b.tree.replace(/@(\d+)@/g,(_,n)=>{const j=b.cuts.indexOf(Number(n));if(j<0||Number(n)>=i)throw Error("Invalid new cut");return ".cut "+j});
    return ["namespace "+name,"private def start : State := ("+[st.level,st.b,st.D,"["+st.xs.join(",")+"]"].join(", ")+")","private def cuts : List VerifiedCut := ["+b.cuts.map(j=>blockName(j)+".checked").join(",")+"]","set_option maxRecDepth 131072 in","private def tree : Cert := "+cert,"set_option maxRecDepth 131072 in","set_option maxHeartbeats 120000000 in","private theorem accepts : checkTree (cuts.map VerifiedCut.state) start.1 start.2.1 start.2.2.1 start.2.2.2 tree = true := by","  decide +kernel","def checked : VerifiedCut := verifyCut start cuts tree accepts","end "+name].join("\n");
  }
  const start=source.indexOf("namespace Boundary4922Chunk00000\n");
  const end=source.indexOf("end Boundary4922Chunk00006\n",start)+"end Boundary4922Chunk00006".length;
  const rewritten=source.slice(0,start)+blocks.map(render).join("\n\n")+source.slice(end).replace("Boundary4922Chunk00006.checked.proof",blockName(blocks.length-1)+".checked.proof");
  return {source:rewritten,stats:{...metrics,chunk_count:blocks.length,max_chunk:Math.max(...blocks.map(b=>b.count)),new_cut_references:blocks.reduce((z,b)=>z+b.cuts.length,0),sizes:blocks.map(b=>b.count),arithmetic:ar.metrics}};
};

if (process.argv.length !== 4) {
  throw Error('Usage: node price-certificates.mjs ORIGINAL.lean RESULT.lean');
}
const source = readFileSync(process.argv[2], 'utf8');
const sha256 = text => createHash('sha256').update(text).digest('hex');
if (sha256(source) !== 'ff2ed0be167307df95b660e8b7aaa792156b233630d558160dde1af97fb21c1f') {
  throw Error('Unexpected original root-4922 source');
}
const generated = rescale(source, verifier.arithmetic(source), 24);
if (sha256(generated.source) !== '88fc67035f7a33308852c519d8af6533ed36eb08bfa2fc014a4657dba65e622b' || Buffer.byteLength(generated.source) !== 147110) {
  throw Error('Generated proof does not match the reviewed source');
}
writeFileSync(process.argv[3], generated.source);
console.log(JSON.stringify(generated.stats, null, 2));
