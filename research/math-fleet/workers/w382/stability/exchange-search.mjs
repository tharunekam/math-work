// Enumerate outside sets and prove both feasibility and minimal obstruction directly in physical coordinates.
import {createHash} from "node:crypto";
import {writeFileSync,writeSync,openSync,closeSync} from "node:fs";

const witness=[0,1,2,4,5,7,8,9,14,15,16,18,29,33,34,36,37,38,42,44,45,47,49,62,63,65,66,67,71,73,74,76,77,78,82,84,85,87,88,89];
const W=new Set(witness);const external=Array.from({length:90},(_,i)=>i).filter(x=>!W.has(x));
function physicalGeometry(witness,external) {
  const W=new Map(witness.map((x,i)=>[x,i])), O=new Map(external.map((x,i)=>[x,i]));
  const groups=new Map(), all=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++) {
    const w=[],o=[];let wm=0n,om=0;
    for(let j=0;j<4;j++){
      const x=a+j*d;
      if(W.has(x)){w.push(W.get(x));wm|=1n<<BigInt(W.get(x));}
      else {o.push(O.get(x));om+=2**O.get(x);}
    }
    if(!o.length)throw Error("invalid witness");
    const entry={id:all.length,a,d,w,o,wm,om};all.push(entry);
    if(!groups.has(om))groups.set(om,[]);
    groups.get(om).push(entry);
  }
  return {groups,all};
}
function decideExchange(geom,chosen,k) {
  const indices=[];for(let j=0;j<50;j++)if(Math.floor(chosen/2**j)%2)indices.push(j);
  let relevant=[];
  function assemble(i,k){if(i===indices.length){const a=geom.groups.get(k);if(a)relevant.push(...a);return;}assemble(i+1,k);assemble(i+1,k+2**indices[i]);}
  assemble(0,0);
  relevant.sort((x,y)=>x.w.length-y.w.length||x.id-y.id);
  const empty=relevant.find(r=>!r.w.length);if(empty)return {tree:[0,empty.id],leaves:1,nodes:1,terms:1};
  const rows=[];
  for(const r of relevant)if(!rows.some(q=>(q.wm&r.wm)===q.wm))rows.push(r);
  let nodes=0,leaves=0,terms=0;
  function solve(remaining,budget) {
    nodes++;if(!remaining.length)return {witness:[]};
    const frequency=new Uint8Array(40);for(const r of remaining)for(const j of r.w)frequency[j]++;
    let order=remaining.map(r=>[r,r.w.reduce((sum,j)=>sum+frequency[j],0)]);
    order.sort((x,y)=>x[0].w.length-y[0].w.length||x[1]-y[1]||x[0].id-y[0].id);
    const pack=[], trials=order.map(x=>x[0]);let used=0n;
    for(const r of trials)if(!(used&r.wm)){pack.push(r.id);used|=r.wm;if(pack.length>budget){leaves++;terms+=pack.length;return [1,...pack];}}
    let root=order[0][0],best=-1;
    for(const [r,fu] of order){const s=10000*(4-r.w.length)+fu;if(s>best){best=s;root=r;}}
    terms++;
    const branches=[];
    for(const j of root.w){const child=solve(remaining.filter(r=>!r.w.includes(j)),budget-1);
      if(child.witness)return {witness:[j,...child.witness]};branches.push(child);}
    return [2,root.id,...branches];
  }
  const tree=solve(rows,k);return tree.witness?tree:{tree,nodes,leaves,terms};
}
function replayRefutation(geom,chosen,k,tree) {
  const seen=new Uint8Array(40);
  function physical(id) {
    const origin=geom.all[id];
    if(!origin||!Number.isInteger(id))throw Error("bad row");
    for(const j of origin.o) if(Math.floor(chosen/2**j)%2!==1)throw Error("outside inclusion");
    for(const j of origin.w)if(seen[j])throw Error("deleted blocker");
    return origin.w;
  }
  function visit(t,left) {
    if(t[0]===0){if(t.length!==2||physical(t[1]).length)throw Error("nonempty conflict");return;}
    if(t[0]===1) {
      if(t.length!==left+2)throw Error("wrong matching");
      const disjoint=new Set();
      for(const id of t.slice(1))for(const j of physical(id)){if(disjoint.has(j))throw Error("overlap");disjoint.add(j);}
      return;
    }
    if(t[0]!==2||left<=0)throw Error("bad branch");
    const row=physical(t[1]);
    if(!row.length||t.length!==row.length+2)throw Error("branch arity");
    for(const [i,j] of row.entries()){seen[j]=1;visit(t[2+i],left-1);seen[j]=0;}
  }
  visit(tree,k);
}function strata(k,geom,callback,ceiling=k+1) {
  const pow=Array.from({length:50},(_,i)=>2**i);
  const levels=[[0]],minimal=[[]];const diagnostics=[];
  for(let n=1;n<=ceiling;n++) {
    const current=levels[n-1],prior=new Set(current),next=[],bad=[];
    let tested=0,totalNodes=0;
    for(const seed of current){
      const top=seed===0?-1:Math.floor(Math.log2(seed));
      const bits=[];for(let i=0;i<=top;i++)if(Math.floor(seed/pow[i])%2)bits.push(i);
      for(let j=top+1;j<50;j++){
        const word=seed+pow[j];
        if(bits.some(i=>!prior.has(word-pow[i])))continue;
        tested++;
        const answer=decideExchange(geom,word,k);
        if(answer.witness){
          const gone=new Set(answer.witness);
          if(gone.size!==answer.witness.length||gone.size>k)throw Error("invalid erasure");
          const positions=new Uint8Array(90);
          witness.forEach((x,idx)=>{if(!gone.has(idx))positions[x]=1;});
          for(const i of [...bits,j])positions[external[i]]=1;
          const check=geom.all.some(({a,d})=>positions[a]&&positions[a+d]&&positions[a+2*d]&&positions[a+3*d]);
          if(check)throw Error("bad attainable extension");
          next.push(word);
          callback?.(true,word,answer.witness);
        }else{
          replayRefutation(geom,word,k,answer.tree);
          totalNodes+=answer.nodes;bad.push(word);callback?.(false,word,answer.tree);
        }
      }
    }
    next.sort((a,b)=>a-b);bad.sort((a,b)=>a-b);
    levels.push(next);minimal.push(bad);diagnostics.push([n,tested,next.length,bad.length,totalNodes]);
    if(!next.length)break;
  }
  return {levels,minimal,diagnostics};
}
function extremalExtensions(k,words,geom) {
  const results=[];
  for(const word of words){
    const active=geom.all.filter(r=>r.o.every(j=>Math.floor(word/2**j)%2===1));
    const minimal=[];
    for(const e of active.slice().sort((a,b)=>a.w.length-b.w.length||a.id-b.id))
      if(!minimal.some(f=>(f.wm&e.wm)===f.wm))minimal.push(e);
    const solutions=new Set(),memo=new Set();
    function enumerate(mask,left){
      const key=mask.toString();if(memo.has(key))return;memo.add(key);
      const rem=minimal.filter(r=>(r.wm&mask)===0n);
      if(!rem.length) {if(left!==0)throw Error("unexpected nearer extremizer");solutions.add(key);return;}
      if(!left||rem[0].w.length===0)return;
      let matched=0,used=0n;
      for(const r of rem)if((used&r.wm)===0n){used|=r.wm;if(++matched>left)return;}
      const freq=Array(40).fill(0);for(const r of rem)for(const j of r.w)freq[j]++;
      const s=rem.slice().sort((a,b)=>a.w.length-b.w.length||b.w.reduce((v,j)=>v+freq[j],0)-a.w.reduce((v,j)=>v+freq[j],0))[0];
      for(const j of s.w)enumerate(mask|(1n<<BigInt(j)),left-1);
    }
    enumerate(0n,k);
    const added=external.filter((_,i)=>Math.floor(word/2**i)%2===1);
    for(const str of solutions){
      const mask=BigInt(str),removed=witness.filter((_,i)=>Boolean((mask>>BigInt(i))&1n));
      const actual=new Set([...witness.filter(x=>!removed.includes(x)),...added]);
      if(actual.size!==40||geom.all.some(({a,d})=>[0,1,2,3].every(j=>actual.has(a+j*d))))throw Error("invalid attained optimum");
      results.push({added,removed});
    }
  }
  return results;
}

const radius=Number(process.argv[2]), output=process.argv[3], tape=process.argv[4];
if(!Number.isInteger(radius)||radius<0||radius>40||!output)throw Error("usage: node exchange-search.mjs RADIUS RECEIPT.json [CERTIFICATES.jsonl]");
const geo=physicalGeometry(witness,external);
const fd=tape?openSync(tape,"w"):undefined;
let result;
try{
  result=strata(radius,geo,fd===undefined?undefined:(accepted,code,cert)=>{
    writeSync(fd,JSON.stringify([accepted,code,cert])+"\n");
  });
}finally{if(fd!==undefined)closeSync(fd);}
const hash=items=>createHash("sha256").update(items.join("\n")+"\n").digest("hex");
const exchanges=extremalExtensions(radius,result.levels[radius]||[],geo);
const receipt={radius,retained:40-radius,
  levels:result.diagnostics.map(([size,tested,accepted,minimal_rejected,refutation_nodes])=>({
    size,tested,accepted,minimal_rejected,refutation_nodes,
    accepted_sha256:hash(result.levels[size]),rejected_sha256:hash(result.minimal[size])})),
  largest_outside:result.levels.findLastIndex(s=>s.length>0),equalities:exchanges};
writeFileSync(output,JSON.stringify(receipt,null,2)+"\n");
console.log(JSON.stringify({radius,largest_outside:receipt.largest_outside,attaining_exchanges:exchanges.length}));
