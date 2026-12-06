import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {gunzipSync} from 'node:zlib';
import {renderCuts} from '../rescaled/typed-cuts.mjs';

const require=createRequire(import.meta.url);
const [directory,rootFolder,acceptedPath,resultPath,prime]=process.argv.slice(2);
const work=path.resolve(directory), repo=path.resolve(rootFolder);
const original=path.join(repo,'research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development/ZeroThree.lean');
const fleet=path.join(repo,'research/math-fleet/workers/w406/zero');
const arithmetic=require(path.join(fleet,'direct/verify_847.cjs')).arithmetic(fs.readFileSync(original,'utf8'));
const {makeAdaptiveChecker,coverPrices}=require(path.join(fleet,'frontier/render_adaptive.cjs'));
const {priceAt}=require(path.join(fleet,'frontier/retune_roots.cjs'));
const sha256=s=>createHash('sha256').update(s).digest('hex');
const blob=s=>createHash('sha1').update("blob "+Buffer.byteLength(s)+"\0"+s).digest('hex');
const originalSource=fs.readFileSync(acceptedPath,'utf8');
if(blob(originalSource)!=='9ed4ba544abde07465657e57f67f2b29531644fa')throw Error("expected the stock-accepted 113 source");
const archive=fs.readFileSync(path.join(work,'zero-roots.jsonl.gz'));
const records=gunzipSync(archive).toString('utf8').trim().split('\n').map(v=>JSON.parse(v));
const parameters = {
  113: {index:0, preorder:3, count:1933, factors:"43,47,61,103,113", limit:28, child:3, D:"8589934592"},
  191: {index:4913, preorder:175347, count:720, factors:"19,43,47,61,103,191", limit:28, child:4, D:"274877906944"},
}[prime];
if(!parameters)throw Error("expected 113 or 191");
const {index,preorder,count,factors,limit,child,D}=parameters;
const target=records[index];
if(records.length!==4958||target.preorder!==preorder||target.rows!==count||target.state.X.join()!==factors)throw Error("original root mismatch");
const tree=makeAdaptiveChecker(arithmetic,priceAt,coverPrices).prove(target.state,10000);
if(!tree.ok)throw Error("adaptive subtree proof failed");
const ceil=(a,b)=>(a+b-1n)/b;
const key=s=>[s.level,s.b,s.D,...s.X].join('/');
const map=new Map(), pricedTree=[]; let edges=0,priced=0; const exponents={};
for(const row of tree.rows){
  const {s}=row,st={level:s.level,b:BigInt(s.b),D:BigInt(s.D),xs:s.X.map(BigInt)};
  const K=6n*st.xs.reduce((a,b)=>a*b,1n);let cert,children=[];
  if(row.terminal){if(st.D<K)throw Error("invalid terminal");}
  else {
    const {p}=row,z=BigInt(p.z),H=BigInt(p.H),M=BigInt(p.M),a=p.a.map(BigInt);
    const m=z<=127n?7n:z<=8191n?13n:z<=131071n?17n:z<=524287n?19n:z<=2147483647n?31n:z<=2305843009213693951n?61n:89n;
    const V=3n*((1n<<m)-2n),tt=H<6n*z-1n?H:6n*z-1n,T=tt>2097153n?tt:2097153n,W=1n<<100n;
    let e=0,den=1n,weights;
    while(true){
      weights=a.map(v=>ceil(v*den,M));
      const sum=weights.reduce((v,f)=>v+f,0n);
      if(((V*den+8n*T*den+sum*T*V)*W+T*V*den)*K<(K-st.D)*T*V*den*W)break;
      if (den>=M)throw Error("strict budget not preserved");
      ++e;den*=2n;
    }
    const bad=arithmetic.price(st.b,st.D,st.xs,z,H,den,weights);
    if(bad)throw Error("dyadic certificate rejected: "+bad);
    const off=weights.map(v=>v-ceil(2n*den,H-1n));
    if(off.some(v=>v<0n))throw Error("price floor");
    const next=arithmetic.successor(st.b,st.D,st.xs,z);
    const keys=next.map(([b,D,X])=>[st.level-1,b,D,...X].join('/'));
    if(keys.join(';')!==row.children.map(key).join(';'))throw Error("successor mismatch");
    children=keys.map(k=>{if(!map.has(k))throw Error("child unavailable");return map.get(k);});
    pricedTree.push({order:pricedTree.length,state:{l:s.level,b:String(s.b),D:String(s.D),X:s.X.map(String)},z:String(z),H:String(H),e:m,scale:String(den),a:weights.map(String),children:row.children.map(key)});
    cert=(children.length?".node":".leaf")+" "+z+" "+H+" "+e+" ["+off.join(',')+"]";
    edges+=children.length;priced++;exponents[e]=(exponents[e]??0)+1;
  }
  const k=key(s);if(map.has(k))throw Error("repeated state");map.set(k,{st,cert,children});
}
if(map.size!==tree.count||edges+1!==tree.count)throw Error("tree count");
const {blocks,blockName,rendered}=renderCuts(map.get(key(target.state)),tree.count,limit,'Boundary'+index+'Chunk');
const oldParent=originalSource.split('\n')[0].slice("import OMAReductions.R_".length);
const parent=oldParent+'_H1_R1';const prefix=originalSource.slice(0,originalSource.indexOf('namespace Boundary4922Chunk00000\n'))
  .replace('import OMAReductions.R_'+oldParent,'import OMAReductions.R_'+parent)
  .replace('The exact prime61-113 successor witness','The exact prime103-'+prime+' successor witness');
const last=blockName(blocks.length-1);
const wrapper=`
theorem Boundary${index} : Valid 42 ${prime} ${D} [${factors}] := ${last}.checked.proof
end MathFleet.W406.Certified

theorem OMA.solution : OMA.R_${parent}.H${child} := by
  change MathFleet.W114.HasWitness 42 ${prime} 0 ${D} {${factors}}
  have derived : MathFleet.W114.Derives 42 ${prime} 0 ${D}
      ([${factors}] : List ℕ).toFinset :=
    MathFleet.W114.ZeroThree.derive_of_valid
      (by decide) (by decide) MathFleet.W406.Certified.Boundary${index}
  have factors : ([${factors}] : List ℕ).toFinset =
      ({${factors}} : Finset ℕ) := by decide
  exact factors ▸ MathFleet.W114.derives_hasWitness derived
`;
const source=prefix+rendered+'\n'+wrapper;
if(Buffer.byteLength(source)>524288||/\b(?:sorry|admit|native_decide)\b/.test(source))throw Error("invalid candidate");
fs.writeFileSync(resultPath,source);fs.writeFileSync(resultPath+'.prices.json',JSON.stringify(pricedTree,(k,v)=>typeof v==='bigint'?v.toString():v));
console.log(JSON.stringify({root:index,original:target,source_sha256:sha256(source),blob:blob(source),bytes:Buffer.byteLength(source),states:tree.count,priced,terminal:tree.term,edges,blocks:blocks.length,max_block:Math.max(...blocks.map(b=>b.count)),exponents,integer_verification:arithmetic.metrics},null,2));

