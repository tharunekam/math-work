import {readFileSync,writeFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

/**
 * Emit a complete standalone Lean proof from a sorted or unsorted collection of
 * canonical mask survivors. Supply n, c, a, d, f for each row. The emitted
 * theorem checks coverage in the Lean kernel; the input is not a coverage axiom.
 * Pass numbers exceeding 2^53-1 as decimal strings.
 */
export function makeLean(template, rawRows, options) {
  const check=(cond,msg)=>{if(!cond)throw Error(msg)};
  const big=value=>{check(typeof value==="string"||typeof value==="bigint"||Number.isSafeInteger(value),"Pass large integers as decimal strings");const n=BigInt(value);check(n>=0n,"Negative certificate input");return n};
  const bound=big(options.bound), stride=8952879122460n, step=278460n;
  const theorem=options.theorem||"SierpinskiRangeExtended", ns=options.namespace||"Extended";
  check(/^[A-Za-z][A-Za-z0-9_]*$/.test(theorem)&&/^[A-Za-z0-9_]+$/.test(ns),"Invalid Lean identifier");
  const limit=options.leafSize??128;
  check(Number.isInteger(limit)&&limit>=1&&limit<=255,"Expected 1..255 keys per packed leaf");
  const width=Number(128n*((bound/stride+128n)/128n));
  check(Number.isSafeInteger(width)&&width>=127,"Bitmap width insufficient for fixed mask family");
  const rows=rawRows.map(row=>{
    let vals=Array.isArray(row)?row:[row.n,row.c??0,row.a??0,row.d??0,row.f??0];
    check(vals.length===5,"Expected n,c,a,d,f");
    const [n,c,a,d,f]=vals.map(big);
    check(n<=bound&&n%step===1n,"Certificate key outside the progression or bound: "+n);
    check(n===1n||(c>1n&&c<n&&n%c===0n)||(a>0n&&d>0n&&f>0n&&(5n*a*a*d+1n)%f===0n&&(n+f)%(5n*a*d)===0n),"Incorrect certificate at "+n);
    return {key:n,values:[c,a,d,f]};
  }).sort((a,b)=>a.key<b.key?-1:a.key>b.key?1:0);
  check(rows.length&&rows[0].key===1n,"Missing the exceptional unit");
  const pos=new Map(), dict=new Map(), tuples=[];
  const bitLength=x=>Math.max(1,x.toString(2).length);
  const maximum=xs=>xs.reduce((m,x)=>x>m?x:m,0n);
  const pack=(values,w)=>{
    const bits=BigInt(w),cap=1n<<bits;
    let packed=0n;
    for(let i=values.length-1;i>=0;i--){const n=values[i];check(n>=0n&&n<cap,"Overflow in packed column");packed=(packed<<bits)|n;}
    return packed;
  };
  const hex=n=>"0x"+n.toString(16);
  for(let i=0;i<rows.length;i++){
    const {key,values:[c,a,d,f]}=rows[i];
    check(i===0||key>rows[i-1].key,"Repeated certificate at "+key);
    const r=key%stride, t=key/stride;
    if(!pos.has(r))pos.set(r,[]);
    pos.get(r).push(t);
    if(c===0n){
      const tag=[a,d,f].join(",");
      if(!dict.has(tag)){dict.set(tag,BigInt(tuples.length));tuples.push([a,d,f]);}
    }
  }
  const bits=[0,1,2].map(k=>bitLength(maximum(tuples.map(x=>x[k]))));
  const [aBits,dBits,fBits]=bits, tupleWidth=aBits+dBits+fBits;
  const tupleCodes=tuples.map(([a,d,f])=>a+(d<<BigInt(aBits))+(f<<BigInt(aBits+dBits)));
  const dictLines=[];
  for(let i=0;i<tupleCodes.length;i+=32)dictLines.push("  | "+i/32+" => "+hex(pack(tupleCodes.slice(i,i+32),tupleWidth)));
  const posRows=[...pos].sort(([a],[b])=>a<b?-1:a>b?1:0).map(([key,values])=>({key,values}));
  const lenBits=bitLength(BigInt(posRows.reduce((m,r)=>Math.max(m,r.values.length),0)));
  const lenBase=1n<<BigInt(lenBits),posBits=bitLength(BigInt(width-1));
  const originalMasks=template.match(/^def masks : List \(ℕ × ℕ\) := \[(.*)\]$/m);
  check(originalMasks,"No canonical mask list in the template");
  const masks=[...originalMasks[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[BigInt(m[1]),BigInt(m[2])]);
  check(masks.length===25,"Expected 25 masks");
  for(const {key} of rows)for(const [q,mask] of masks)check(Boolean((mask>>(key%q))&1n),"Mask excludes spurious certificate at "+key);
  const proofStats={};
  function emitTree(items,name,type,isPosition){
    const defs=[];let inner=0;
    const depth=[0];
    function sub(lo,hi,level){
      depth[0]=Math.max(level,depth[0]);
      const count=hi-lo;
      if(!count)return ".empty";
      if(count<=limit){
        const group=items.slice(lo,hi), base=(group[0].key-1n)/step;
        const keys=group.map(row=>(row.key-1n)/step-base);
        const kb=bitLength(maximum(keys));
        const pool=[];
        const values=group.map(row=>{
          if(isPosition){let v=BigInt(pool.length)*lenBase+BigInt(row.values.length);pool.push(...row.values);return v;}
          const [c,a,d,f]=row.values;
          return c!==0n?2n*c:2n*dict.get([a,d,f].join(","))+1n;
        });
        const vb=bitLength(maximum(values)),vk=pack(keys,kb),vv=pack(values,vb);
        const field=(packed,w,i)=>(packed>>BigInt(w*i))% (1n<<BigInt(w));
        const poolValue=isPosition?pack(pool,posBits):0n;
        for(let i=0;i<count;i++){
          const restored=(base+field(vk,kb,i))*step+1n;
          const desc=field(vv,vb,i);
          check(restored===group[i].key&&desc===values[i],"Failed packed-key replay");
          if(isPosition){
            const offset=Number(desc/lenBase),length=Number(desc%lenBase);
            check(length===group[i].values.length&&group[i].values.every((t,j)=>field(poolValue,posBits,offset+j)===t),"Failed position replay");
          }else{
            const tuple=desc%2n===0n?[desc/2n,0n,0n,0n]:[0n,...tuples[Number(desc/2n)]];
            check(tuple.every((n,j)=>n===group[i].values[j]),"Failed certificate replay");
          }
        }
        const leaf=name+"Piece"+defs.length;
        defs.push("private def "+leaf+" : "+type+" :=\n  .packed "+[base,kb,hex(vk),vb,hex(vv),count,...(isPosition?[hex(poolValue)]:[])].join(" "));
        return leaf;
      }
      inner++;
      const mid=lo+Math.floor(count/2), row=items[mid];
      const val=isPosition?"["+row.values.join(",")+"]":"("+row.values.join(",")+")";
      return "(.node "+row.key+" "+val+" "+sub(lo,mid,level+1)+" "+sub(mid+1,hi,level+1)+")";
    }
    const result=sub(0,items.length,0);
    proofStats[name]={keys:items.length,packed_leaves:defs.length,pivots:inner,max_depth:depth[0]};
    return defs.join("\n\n")+"\n\ndef "+name+" : "+type+" := "+result;
  }
  let src=template;
  function rep(rx,repl,label){let count=0;src=src.replace(rx,(...args)=>{count++;return typeof repl==="function"?repl(...args):repl});check(count>0,"Template lacks "+label);}
  rep(/private def tupleGroup : ℕ → ℕ\n(?:  \| [\s\S]*?)  \| _ => 0/,"private def tupleGroup : ℕ → ℕ\n"+dictLines.join("\n")+"\n  | _ => 0","dictionary");
  rep(/let v := field \(tupleGroup \(i\/32\)\) \d+ \(i%32\)/,"let v := field (tupleGroup (i/32)) "+tupleWidth+" (i%32)","tuple width");
  rep(/\(0, v%\d+, \(v >>> \d+\)%\d+, v >>> \d+\)/,"(0, v%"+(1n<<BigInt(aBits))+", (v >>> "+aBits+")%"+(1n<<BigInt(dBits))+", v >>> "+(aBits+dBits)+")","tuple fields");
  rep(/field pool \d+ off/,"field pool "+posBits+" off","position bits");
  rep(/readPositions pool \(code%\d+\) \(code\/\d+\)/,"readPositions pool (code%"+lenBase+") (code/"+lenBase+")","position counts");
  rep(/private def certificatesPiece0 : CertTree :=[\s\S]+?^def certificates : CertTree :=[^\n]*/m,emitTree(rows,"certificates","CertTree",false),"certificate tree");
  rep(/private def positionsTreePiece0 : ResidueTree :=[\s\S]+?^def positionsTree : ResidueTree :=[^\n]*/m,emitTree(posRows,"positionsTree","ResidueTree",true),"position tree");
  let patCount=0;
  rep(/^def pat(\d+) : BasisPattern := ⟨(\d+),(\d+),(\d+),0x[0-9a-f]+⟩$/gm,(_,name,qs,ms,inv)=>{
    const q=BigInt(qs),mask=BigInt(ms);let code=0n;
    check((stride*BigInt(inv))%q===1n,"Wrong modular inverse");
    for(let i=BigInt(width)+q-1n;i>=0n;i--)code=(code<<1n)|((mask>>((stride*i)%q))&1n);
    check((code>>q)===(code%(1n<<BigInt(width))),"Basis periodicity failed");
    patCount++;
    return "def pat"+name+" : BasisPattern := ⟨"+qs+","+ms+","+inv+","+hex(code)+"⟩";
  },"basis patterns");
  check(patCount===20,"Expected 20 packed basis patterns");
  rep(/\b10000000000000000\b/g,String(bound),"old numerical bound");
  rep(/def width : ℕ := 1152/,"def width : ℕ := "+width,"bitmap width");
  rep(/change n \/ 8952879122460 < 1152/,"change n / 8952879122460 < "+width,"bitmap numeric inequality");
  rep(/SierpinskiRangeSixteen/g,theorem,"theorem name");
  rep(/(Sierpinski(?:Bitmap|Compact|Finite)Range)16/g,(_,name)=>name+ns,"implementation namespace");
  rep(/13,824 mask survivors/,rows.length.toLocaleString("en-US")+" mask survivors","source comment");
  return {source:src,stats:{bound:String(bound),bitmap_width:width,position_bits:posBits,length_bits:lenBits,tuple_widths:bits,dictionary:tuples.length,trees:proofStats}};
}
if(process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href){
  const [templatePath,rowsPath,bound,namespace,theorem,out]=process.argv.slice(2);
  if(!out)throw Error("Usage: node emit-finite-range.mjs CompactRangeSixteen.lean rows.jsonl BOUND NAMESPACE THEOREM Output.lean");
  const template=readFileSync(templatePath,"utf8"), certs=readFileSync(rowsPath,"utf8");
  let rows;
  if(rowsPath.endsWith(".lean")){
    rows=[...certs.matchAll(/\.node (\d+) \((\d+),(\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1,6));
  }else if(rowsPath.endsWith(".jsonl")||rowsPath.endsWith(".ndjson")){
    rows=certs.split(/\r?\n/).filter(s=>s.trim()).map(s=>JSON.parse(s));
  }else{
    const parsed=JSON.parse(certs); rows=Array.isArray(parsed)?parsed:parsed.rows;
  }
  if(!Array.isArray(rows))throw Error("Expected rows array, newline-delimited records or explicit certificate-tree Lean source");
  const result=makeLean(template,rows,{bound,namespace,theorem});
  writeFileSync(out,result.source);
  process.stdout.write(JSON.stringify(result.stats,null,2)+"\n");
}
