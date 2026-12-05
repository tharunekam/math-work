function auditRows(source, mutation) {
  const rows = [...source.matchAll(/private def certRow(\d+) : QuotientRow :=\s*⟨(\d+), (\[[^\n]*?\]), (\d+), (\[[^\n]*?\]), (\[[^\n]*?\])⟩/g)].map((m,i)=>{
    if (Number(m[1])!==i) throw Error("row order");
    const tuples=s=>JSON.parse(s.replaceAll("(","[").replaceAll(")","]").replace(/\d+/g,x=>'"'+x+'"'));
    return {k:Number(m[2]),edges:tuples(m[3]).map(a=>a.map(Number)),p:Number(m[4]),denials:tuples(m[5]).map(BigInt),moves:tuples(m[6]).map(([k,a,w])=>[Number(k),BigInt(a),BigInt(w)])};
  });
  if(rows.length!==98)throw Error("row count");
  if(mutation==="cycle") {const row=rows.find(x=>x.moves.some(m=>m[1]%2n===1n));row.moves.find(m=>m[1]%2n===1n)[1]=1n}
  if(mutation==="denial") rows[0].denials[0]=0n;
  if(mutation==="embedding") {const row=rows.find(x=>x.moves.some(m=>m[1]%2n===0n));row.moves.find(m=>m[1]%2n===0n)[2]=1n}
  const label=(a,b)=>Math.min(a,b)+","+Math.max(a,b);
  const range=n=>Array.from({length:n},(_,i)=>i);
  const mask=a=>a.reduce((m,i)=>m+2**i,0);
  const word=(w,i)=>Number(w/(32n**BigInt(i))%32n);
  const decode=w=>range(w >= 2n**40n?8:4).map(i=>word(w,i));
  const stats={rows:0,denials:0,cycles:0,embeddings:0,deadEnds:0,maxVertices:0};
  const deps=new Map();
  for(const [idx,{k,p,edges,denials,moves}] of rows.entries()){
    if(!(p<k&&k<=16)||edges.some(([a,b])=>!(a<b&&b<k)))throw Error("invalid graph in row "+idx);
    const E=new Set(edges.map(([a,b])=>label(a,b)));
    const edge=(a,b)=>E.has(label(a,b));
    const known=range(k).filter(j=>edge(p,j));
    if(known.length>3)throw Error("growth degree "+idx);
    const checkPath=(v,k,e)=>{if(v.some(x=>x<0||x>=k)||new Set(v).size!==v.length||v.slice(1).some((b,i)=>!e(v[i],b)))throw Error("invalid path in row "+idx)};
    const blocked=new Set();
    for(const w of denials){
      const v=decode(w);checkPath(v,k,edge);
      if(v[0]!==p||known.includes(v.at(-1)))throw Error("invalid blocked neighbor");
      blocked.add(v.at(-1)); stats.denials++;
    }
    const movesBy=new Map(moves.map(([b,a,c])=>[b,[a,c]]));
    if(movesBy.size!==moves.length)throw Error("duplicate move");
    const choices=[];
    const build=(start,added)=>{
      const B=known.concat(added); const fresh=3-B.length;
      if(fresh>=0&&k+fresh<=16)choices.push(B);
      if(fresh===0)return;
      for(let i=start;i<k;i++){
        if(i!==p&&!known.includes(i)&&!blocked.has(i))build(i+1,added.concat(i));
      }
    };
    build(0,[]);
    if(choices.length!==moves.length)throw Error("incorrect number of choices "+idx+" "+choices.length+" "+moves.length);
    if(choices.length===0)stats.deadEnds++;
    const children=[];
    for(const B of choices){
      const move=movesBy.get(mask(B));if(!move)throw Error("unhandled move");
      const [action,code]=move,n=k+3-B.length;
      const extra=new Set(B.concat(range(n-k).map(i=>k+i)));
      const has=(a,b)=>edge(a,b)||(a===p&&extra.has(b))||(b===p&&extra.has(a));
      if(action%2n===1n){
        const v=decode(action/2n);checkPath(v,n,has);
        if(!has(v[0],v.at(-1)))throw Error("missing last edge");stats.cycles++;
      }else{
        const j=Number(action/2n);if(!(0<=j&&j<idx))throw Error("forward reference");
        const child=rows[j],names=range(child.k).map(i=>code===0n?i:word(code,i));
        if(names.some(v=>v<0||v>=n)||new Set(names).size!==names.length||child.edges.some(([a,b])=>!has(names[a],names[b])))throw Error("invalid embedding in row "+idx);
        children.push(j);stats.embeddings++;
      }
    }
    deps.set(idx,children);stats.maxVertices=Math.max(stats.maxVertices,k);stats.rows++;
  }
  const reachable=new Set(),stack=[97];while(stack.length){const j=stack.pop();if(reachable.has(j))continue;reachable.add(j);stack.push(...deps.get(j))}
  if(reachable.size!==98||rows[97].k!==3||JSON.stringify(rows[97].edges)!=="[[0,1],[0,2],[1,2]]")throw Error("wrong root");
  stats.reachable=reachable.size; return stats;
}

// Invoke with the assembled Lean proof path as the only argument.
import { readFileSync } from "node:fs";
const source = readFileSync(process.argv[2], "utf8");
const stats = auditRows(source);
for (const mutation of ["cycle", "denial", "embedding"]) {
  let rejected = false;
  try { auditRows(source, mutation); } catch { rejected = true; }
  if (!rejected) throw new Error("Undetected corrupted " + mutation);
}
console.log(JSON.stringify(stats, null, 2));
