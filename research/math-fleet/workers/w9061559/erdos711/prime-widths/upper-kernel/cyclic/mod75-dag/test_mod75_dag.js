"use strict";

function runControls(checkCertificate,certificateText) {
  function nodeWithEdges(s) {return s.nodes.find(a => a[3].length>0);}
  function firstNontrivial(c) {return c.seeds.find(s => s.nodes.length>2 && nodeWithEdges(s));}
  const good=checkCertificate(JSON.parse(certificateText));
  const testCases=[
    ["wrong modulus",c=>{c.modulus=74;}],
    ["wrong scale",c=>{c.width=110;}],
    ["missing feasible seed",c=>{c.seeds.shift();}],
    ["erased active row",c=>{firstNontrivial(c).order.pop();}],
    ["forged root cutoff",c=>{firstNontrivial(c).root=-1;}],
    ["missing child",c=>{nodeWithEdges(firstNontrivial(c))[3].pop();}],
    ["extra child",c=>{nodeWithEdges(firstNontrivial(c))[3].push(0);}],
    ["forward reference",c=>{const s=firstNontrivial(c);nodeWithEdges(s)[3][0]=s.nodes.length;}],
    ["wrong earlier child",c=>{const s=c.seeds.find(s=>s.nodes.some(a=>a[3].length>1));
       const a=s.nodes.find(a=>a[3].length>1);a[3][1]=a[3][0];}],
    ["impossible demand",c=>{firstNontrivial(c).nodes[0][1]=0;}],
    ["extra residue outside the group",c=>{firstNontrivial(c).nodes[0][2].push(75);}],
    ["masked residue replaced by seed residue",c=>{const s=firstNontrivial(c);
       const a=s.nodes.find(a=>a[2].length);a[2][0]=0;}],
    ["spurious node",c=>{const s=firstNontrivial(c);s.nodes.push(s.nodes[0]);}]
  ];
  const corruptions=[];
  for(const [name,edit] of testCases){
    const bad=JSON.parse(certificateText);
    edit(bad);
    let reason=null;
    try {checkCertificate(bad);} catch(error) {reason=error.message;}
    if(reason===null) throw Error("Corrupt certificate accepted: "+name);
    corruptions.push({name,rejected:reason});
  }
  function hallObstruction(m,w,starts) {
    const points=new Set();
    for(const [p,a] of starts){
      for(let j=0;j<Math.floor(w/p);j++) points.add((a+p*j)%m);
    }
    if(new Set(starts.map(a=>a[0])).size!==starts.length || points.size>=starts.length) {
      throw Error("Failed to decode negative mathematical control");
    }
    return {modulus:m,width:w,starts,union:[...points].sort((a,b)=>a-b)};
  }
  return {accepted:{modulus:good.modulus,width:good.width,states:good.states,links:good.links},
    corruptions,mathematicalControls:[
      hallObstruction(74,111,[[31,0],[41,0],[43,62],[53,62],[59,41]]),
      hallObstruction(75,110,[[37,36],[41,32],[43,36],[47,32],[53,20],[59,20]])
    ]};
}

if (typeof module!=="undefined" && require.main===module) {
  const fs=require("node:fs"),{checkCertificate}=require("./verify_mod75_dag.js");
  const path=process.argv[2];if(!path) throw Error("Pass the certificate JSON path");
  process.stdout.write(JSON.stringify(runControls(checkCertificate,fs.readFileSync(path,"utf8")))+"\n");
}
