import { canonicalInputs, certificateStreams } from "./omission-inputs.mjs";

/** Replay each dictionary root using the original physical progression and the complete right19 diagram. */
function replayOmissions(words,diagram,table,roots) {
  const width=22, full=(1<<width)-1, all=[], rows=[];
  for(let step=1;3*step<67;step++) {
    for(let start=0;start<45&&start+3*step<67;start++) {
      const positions=[start,start+step,start+2*step,start+3*step];
      const before=positions.filter(i=>i<45), after=positions.filter(i=>i>=45);
      if(!after.length)continue;
      const item={before:before.reduce((m,i)=>m|(1n<<BigInt(i)),0n),after:after.map(i=>i-45)};
      all.push(item);
      if(after.length===2||after.length===3)rows.push(item);
    }
  }
  if(rows.length!==161||words.length!==roots.length)throw Error("Invalid input dimensions");
  for(let i=0;i<table.length;i++) {
    const [rule,...children]=table[i],row=rows[rule];
    if(!row||children.length!==row.after.length||children.some(k=>k<0||k>i))throw Error("Non-topological dictionary");
  }
  const truth=new Int8Array(1<<width);
  function viable(mask) {
    if(truth[mask])return truth[mask]>0;
    let id=diagram.length+1;
    while(id>1){const [bit,off,on]=diagram[id-2];id=mask&(1<<bit)?on:off;}
    truth[mask]=id===1?1:-1;
    return id===1;
  }
  let excluded=0,open=0,visits=0,leaves=0,survivorChecks=0;
  const singles=all.filter(r=>r.after.length===1),used=new Set();
  function check(id,left,mask) {
    visits++;
    if(id===0) {
      if(viable(mask))throw Error("Positive diagram terminal used for omission");
      leaves++;
      return;
    }
    if(!Number.isInteger(id)||id<1||id>table.length)throw Error("Invalid dictionary address");
    used.add(id);
    const [r,...children]=table[id-1],row=rows[r];
    if((left&row.before)!==row.before)throw Error("Left premise missing from the alleged progression");
    for(const [i,site] of row.after.entries()) {
      if(!(mask&(1<<site)))throw Error("Branch omits an absent site");
      check(children[i],left,mask&~(1<<site));
    }
  }
  for(let i=0;i<words.length;i++) {
    const left=BigInt(words[i]);let mask=full;
    for(const r of singles)if((left&r.before)===r.before)mask&=~(1<<r.after[0]);
    if(roots[i]!==-1) {check(roots[i],left,mask);excluded++;continue;}
    const forbidden=rows.filter(r=>(left&r.before)===r.before).map(r=>r.after.reduce((v,j)=>v|1<<j,0));
    function survivor(allowed) {
      survivorChecks++;
      if(!viable(allowed))return false;
      const conflict=forbidden.find(r=>(allowed&r)===r);
      if(conflict===undefined)return true;
      for(let j=0;j<width;j++)if((conflict&(1<<j))&&survivor(allowed&~(1<<j)))return true;
      return false;
    }
    if(!survivor(mask))throw Error("A survivor lacks a compatible near-right footprint");
    open++;
  }
  if(used.size!==table.length)throw Error("Unreachable dictionary entries");
  return {excluded,uncovered:open,nodes_used:used.size,certificate_visits:visits,negative_leaves:leaves,
    survivor_search_visits:survivorChecks};
}

const { words, diagram } = canonicalInputs();
const { nodes, roots } = certificateStreams();
const arities=[];
for (let d=1;3*d<67;d++) {
  for (let a=0;a<45 && a+3*d<67;a++) {
    const right=[0,1,2,3].filter(k=>a+k*d>=45).length;
    if (right===2 || right===3) arities.push(right);
  }
}
const table=[];
for (let i=0;i<nodes.length;) {
  const rule=nodes[i++],length=arities[rule];
  if (!length || i+length>nodes.length) throw Error("Malformed omission node");
  table.push([rule,...nodes.slice(i,i+length)]);
  i+=length;
}
const receipt=replayOmissions(words,diagram,table,roots);
if (receipt.excluded!==196988 || receipt.uncovered!==68791) throw Error("Unexpected classification");
console.log(JSON.stringify(receipt,null,2));
