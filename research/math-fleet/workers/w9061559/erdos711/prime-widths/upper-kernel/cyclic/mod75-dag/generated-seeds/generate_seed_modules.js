"use strict";

function generate(c, mode="sparse") {
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  assert(mode==="sparse"||mode==="literal","mode");
  const ps=Array.from({length:58},(_,i)=>i+2).filter(p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true});
  const mask=a=>a.reduce((m,x)=>m|(1n<<BigInt(x)),0n);
  const pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
  const phase=(p,a)=>mask(Array.from({length:Math.floor(111/p)},(_,j)=>(a+j*p)%75));
  const list=a=>"["+a.join(", ")+"]";
  const files={},receipt={mode,seeds:0,states:0,links:0,branches:0,free:0,overflow:0,counts:0,optionChecks:0,keptOptions:0,files:[]};
  assert(c.schema==="cyclic-row-rejection-1"&&c.modulus===75&&c.width===111,"schema");
  let at=0;
  for(let k=2;k<=ps.length;k++)for(let h=0;h+k<=ps.length;h++){
    const base=phase(ps[h],0),r=k-1-pop(base);
    if(r<0)continue;
    const s=c.seeds[at++];assert(s.k===k&&s.prime===ps[h],"seed");
    let need=k; const opts=new Map(),freeLabels=[],excludedLabels=[];
    for(const p of ps.slice(h)){
      const a=[...new Set(Array.from({length:75},(_,j)=>phase(p,j)&~base).filter(x=>pop(x)<=r))];
      if(a.includes(0n)){need--;freeLabels.push(p)}else if(a.length)opts.set(p,a);else excludedLabels.push(p);
    }
    assert(s.order.length===opts.size&&new Set(s.order).size===opts.size&&s.order.every(p=>opts.has(p)),"order");
    const rows=s.order.map(p=>opts.get(p)),len=rows.length;
    const name=`Seed${k}P${ps[h]}`, ns=`CyclicHall.RowDAG.Cert.${name}`;
    const lines=["prelude",`import ${mode==="sparse"?"SparseRules":"BitmaskRules"}`,"",`namespace ${ns}`,"set_option maxRecDepth 30000","set_option maxHeartbeats 0",`def suffix${len} : List (List Nat) := []`];
    for(let i=len-1;i>=0;i--)lines.push(`def suffix${i} : List (List Nat) := ${list(rows[i])} :: suffix${i+1}`);
    const used=new Set(),keys=new Set();
    function ref(id,i,n,x,ceil){
      assert(n>0,"demand");
      if(n>len-i){assert(id===-1,"count id");receipt.counts++;return "(.count (by decide))"}
      assert(Number.isSafeInteger(id)&&id>=0&&id<ceil,"bad reference");
      const [j,m,y]=s.nodes[id];assert(j===i&&m===n&&mask(y)===x,"bad state");
      used.add(id);return "node"+id;
    }
    for(let id=0;id<s.nodes.length;id++){
      const [i,n,a,refs]=s.nodes[id],x=mask(a);
      assert(Number.isSafeInteger(i)&&i>=0&&i<len&&Number.isSafeInteger(n)&&n>0&&n<=len-i&&a.every(v=>Number.isSafeInteger(v)&&v>=0&&v<75)&&a.every((v,j)=>j===0||a[j-1]<v)&&pop(x)===a.length&&pop(x)<=r&&(x&base)===0n,"state");
      const key=`${i}:${n}:${x}`;assert(!keys.has(key),"duplicate state");keys.add(key);
      const row=rows[i];let body,idx=0;
      if(row.some(t=>(t&x)===t)){
        body=".free "+ref(refs[idx++],i+1,n-1,x,id);
        receipt.free++;
      }else{
        const children=[...new Set(row.map(t=>x|t).filter(y=>pop(y)<=r))].sort((a,b)=>a<b?-1:a>b?1:0);
        const refsByMask=new Map(children.map(y=>[y,ref(refs[idx++],i+1,n-1,y,id)]));
        const skip=n<len-i?ref(refs[idx++],i+1,n,x,id):ref(-1,i+1,n,x,id);
        let take="nilAll";const kept=row.filter(t=>pop(x|t)<=r);
        const chosen=mode==="sparse"?kept:row;
        for(const t of row){receipt.optionChecks++;if(pop(x|t)>r)receipt.overflow++;else receipt.keptOptions++}
        assert(row.every(t=>pop(x|t)>r||kept.includes(t)),"bad sparse cover");
        for(let j=chosen.length-1;j>=0;j--){
          const y=x|chosen[j];let proof;
          if(pop(y)>r)proof="(.budget (by decide))";
          else{
            proof=refsByMask.get(y);assert(proof!==undefined,"missing union");
            // Lean elaboration need not reduce a large Nat bitwise-or during defeq.
            // Transport each existing certificate across an explicit kernel-decided equality.
            if(proof.startsWith("node")) proof=`(Eq.mpr (congrArg (fun z : Nat => Judg ${r} suffix${i+1} ${n-1} z) (show (${x} ||| ${chosen[j]} : Nat) = ${y} from by decide)) ${proof})`;
          }
          take=`(consAll (x := ${chosen[j]}) ${proof} ${take})`;
        }
        if(mode==="sparse")take=`(takeSparse (kept := ${list(kept)}) (by decide) ${take})`;
        body=`.branch ${skip} ${take}`;
        receipt.branches++;
      }
      assert(idx===refs.length,"extra refs");receipt.links+=idx;receipt.states++;
      lines.push(`private theorem node${id} : Judg ${r} suffix${i} ${n} ${x} := ${body}`);
    }
    const root=ref(s.root,0,need,0n,s.nodes.length);
    assert(used.size===s.nodes.length,"unused state");
    lines.push("",`theorem root_rejection : Judg ${r} suffix0 ${need} 0 := ${root}`,"#print axioms root_rejection",`end ${ns}`,"");
    const source=lines.join("\n");
    files[name+".lean"]=source;
    receipt.seeds++;receipt.files.push({name:name+".lean",states:s.nodes.length,chars:source.length,budget:r,need,base:String(base),order:s.order,freeLabels,excludedLabels});
  }
  assert(at===c.seeds.length,"extra seed");
  receipt.totalChars=Object.values(files).reduce((a,b)=>a+b.length,0);
  return {files,receipt};
}
module.exports={generate};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const c=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  const mode=process.argv[4]||"sparse";
  const out=generate(c,mode),dest=process.argv[3];
  if(!dest)throw Error("usage: node generate_seed_modules.js cert.json out-dir [sparse|literal]");
  fs.mkdirSync(dest,{recursive:true});
  for(const [name,source] of Object.entries(out.files))fs.writeFileSync(path.join(dest,name),source);
  process.stdout.write(JSON.stringify(out.receipt,null,2)+"\n");
}
