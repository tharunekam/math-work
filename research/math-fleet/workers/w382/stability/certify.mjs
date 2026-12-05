// Independent positive certificates for the neighborhood of a 40-point progression-free set.
import {createHash} from "node:crypto";
import {writeFileSync} from "node:fs";
import {gzipSync} from "node:zlib";
const witness=[0,1,2,4,5,7,8,9,14,15,16,18,29,33,34,36,37,38,42,44,45,47,49,62,63,65,66,67,71,73,74,76,77,78,82,84,85,87,88,89];
const W=new Set(witness);const external=Array.from({length:90},(_,i)=>i).filter(x=>!W.has(x));
const obstructions=new Map(external.map(x=>[x,[]]));
for(let d=1;3*d<90;d++) for(let a=0;a+3*d<90;a++){
  const ap=[a,a+d,a+2*d,a+3*d],out=ap.filter(x=>!W.has(x));
  if(!out.length)throw Error("witness contains an AP");
  if(out.length===1)obstructions.get(out[0]).push(ap.filter(i=>W.has(i)));
}
function neighborsAt(maximum) {
  const ordered=external.map((x,i)=>[x,i]);
  const apRows=[],incident=witness.map(()=>[]),live=new Uint8Array(external.length);
  for(const [x,j] of ordered){
    for(const points of obstructions.get(x)){
      const r=apRows.length;apRows.push(j);live[j]++;
      for(const p of points)incident[witness.indexOf(p)].push(r);
    }
  }
  const powers=external.map((_,j)=>2**j),possible=[...Array(maximum+2)].map(()=>new Set());
  const hits=new Uint8Array(apRows.length);
  const occupied=new Uint8Array(90);for(const x of witness)occupied[x]=1;
  const touches=Array.from({length:90},()=>[]);
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++) {
    const row=[a,a+d,a+2*d,a+3*d];for(const x of row) touches[x].push(row);
  }
  function sets(start,k,room,freeCode){
    if(k===maximum){
      const pick=[];
      while(freeCode){const low=freeCode%4294967296;const pos=low?31-Math.clz32(low&-low):32+31-Math.clz32((freeCode/4294967296)&-(freeCode/4294967296));pick.push(pos);freeCode-=powers[pos];}
      const dfs=(j,count,code)=>{
        if(j===pick.length){possible[count].add(code);return;}
        dfs(j+1,count,code);
        const idx=pick[j],x=external[idx];occupied[x]=1;
        if(!touches[x].some(ap=>ap.every(q=>occupied[q])))dfs(j+1,count+1,code+powers[idx]);
        occupied[x]=0;
      };
      dfs(0,0,0);return;
    }
    for(let i=start;i<=40-maximum+k;i++){
      let added=0,coef=0;
      for(const r of incident[i])if(hits[r]++===0&&--live[apRows[r]]===0){added++;coef+=powers[apRows[r]];}
      occupied[witness[i]]=0;sets(i+1,k+1,room+added,freeCode+coef);occupied[witness[i]]=1;
      for(const r of incident[i])if(--hits[r]===0)live[apRows[r]]++;
    }
  }
  sets(0,0,0,0);return possible.map(t=>Array.from(t).sort((a,b)=>a-b));
}
function minimalNonfaces(faces, range=50) {
  const levels=faces.map(f=>new Set(f)), border=faces.map(()=>[]);
  for(let k=0;k<faces.length-1;k++)for(const b of faces[k]){
    let top=b===0?-1:Math.floor(Math.log2(b));
    for(let j=top+1;j<range;j++){
      const c=b+2**j;
      if(levels[k+1].has(c)) continue;
      let ok=true;
      for(let i=0;i<=top&&ok;i++)if(Math.floor(b/2**i)%2&&!levels[k].has(c-2**i))ok=false;
      if(ok)border[k+1].push(c);
    }
  }
  return border;
}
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
function physicalRefutation(geom,chosen,k) {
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
    nodes++;if(!remaining.length)throw Error("missing obstruction "+chosen+" "+budget);
    const frequency=new Uint8Array(40);for(const r of remaining)for(const j of r.w)frequency[j]++;
    let order=remaining.map(r=>[r,r.w.reduce((sum,j)=>sum+frequency[j],0)]);
    order.sort((x,y)=>x[0].w.length-y[0].w.length||x[1]-y[1]||x[0].id-y[0].id);
    const pack=[], trials=order.map(x=>x[0]);let used=0n;
    for(const r of trials)if(!(used&r.wm)){pack.push(r.id);used|=r.wm;if(pack.length>budget){leaves++;terms+=pack.length;return [1,...pack];}}
    let root=order[0][0],best=-1;
    for(const [r,fu] of order){const s=10000*(4-r.w.length)+fu;if(s>best){best=s;root=r;}}
    terms++;
    return [2,root.id,...root.w.map(j=>solve(remaining.filter(r=>!r.w.includes(j)),budget-1))];
  }
  const tree=solve(rows,k);return {tree,nodes,leaves,terms};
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
}
function cardinalTree(border,k,n=50) {
  const id=new Map(border.map((m,i)=>[m,i]));
  const powers=Array.from({length:n},(_,i)=>2**i);
  const yes=[],denied=new Set();
  let nodes=0,leaves=0,uses=0,maximumDepth=0;
  function walk(depth){
    nodes++;maximumDepth=Math.max(maximumDepth,depth);
    const sub=[0];for(const i of yes){const w=powers[i],n=sub.length;for(let j=0;j<n;j++)sub.push(sub[j]+w);}
    for(const m of sub)if(id.has(m)) {leaves++;uses++;return [0,id.get(m)];}
    const open=[],blocked=[];
    for(let i=0;i<n;i++) {
      if(yes.includes(i)||denied.has(i))continue;
      let reason;
      for(const m of sub){reason=id.get(m+powers[i]);if(reason!==undefined)break;}
      if(reason===undefined)open.push(i);else blocked.push([i,reason]);
    }
    if(yes.length+open.length<=k){leaves++;uses+=blocked.length;return [1,blocked];}
    const scores=new Uint16Array(n);
    for(let a=0;a<open.length;a++)for(let b=a+1;b<open.length;b++) {
      const w=powers[open[a]]+powers[open[b]];
      if(sub.some(m=>id.has(m+w))){scores[open[a]]++;scores[open[b]]++;}
    }
    let x=open[0];for(const i of open)if(scores[i]>scores[x])x=i;
    yes.push(x);const on=walk(depth+1);yes.pop();denied.add(x);const off=walk(depth+1);denied.delete(x);
    return [2,x,on,off];
  }
  const tree=walk(0);return {tree,summary:{nodes,leaves,uses,maximumDepth}};
}
function replayCardinal(tree,border,k,n=50) {
  const clauses=border.map(BigInt),full=(1n<<BigInt(n))-1n;
  function run(t,yes,no){
    if((yes&no)!==0n)throw Error("inconsistent path");
    if(t[0]===0){if(t.length!==2||clauses[t[1]]===undefined||(clauses[t[1]]&yes)!==clauses[t[1]])throw Error("false conflict");return;}
    if(t[0]===1){
      let excluded=no;
      for(const [i,r] of t[1]){const b=1n<<BigInt(i),c=clauses[r];if(!(b&full)||(yes&b)||c===undefined||((yes|b)&c)!==c)throw Error("unjustified exclusion");excluded|=b;}
      if((full^excluded).toString(2).replaceAll("0","").length>k)throw Error("insufficient exclusions");
      return;
    }
    if(t.length!==4||t[0]!==2||!Number.isInteger(t[1])||t[1]<0||t[1]>=n)throw Error("invalid split");
    const b=1n<<BigInt(t[1]);if((yes|no)&b)throw Error("repeated split");run(t[2],yes|b,no);run(t[3],yes,no|b);
  }
  run(tree,0n,0n);
}
const radius=Number(process.argv[2]);
const dest=process.argv[3];
if(!Number.isInteger(radius)||radius<0||radius>6||!dest)throw Error("usage: node certify.mjs RADIUS OUTPUT_STEM");
const faces=neighborsAt(radius), groups=minimalNonfaces(faces), border=groups.flat();
const geometry=physicalGeometry(witness,external);
const upper=faces.findLastIndex(f=>f.length>0);
const found=cardinalTree(border,upper);
replayCardinal(found.tree,border,upper);
const rows=[];
let nodes=0,leaves=0,terms=0,largest=0;
for(const code of border){
  const result=physicalRefutation(geometry,code,radius);
  replayRefutation(geometry,code,radius,result.tree);
  rows.push([code,result.tree]);
  nodes+=result.nodes;leaves+=result.leaves;terms+=result.terms;largest=Math.max(largest,result.nodes);
}
const proof={radius,upper,witness,external,physical:rows,cardinality:found.tree};
const serial=JSON.stringify(proof);
const digest=createHash("sha256").update(serial).digest("hex");
const receipt={radius,upper,allowed:faces.map(v=>v.length),minimal:groups.map(v=>v.length),
  physical:{roots:border.length,nodes,leaves,terms,largest},cardinality:found.summary,sha256:digest};
writeFileSync(dest+".json.gz",gzipSync(serial,{level:9,mtime:0}));
writeFileSync(dest+".receipt.json",JSON.stringify(receipt,null,2)+"\n");
console.log(JSON.stringify(receipt));
