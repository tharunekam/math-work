"use strict";
function makeTerminalLean(graphs,certificates){
 let result="prelude\nimport Init.Omega\n\nnamespace FleetHelpers.UncoveredPairTerminal\n\nprivate theorem boundedZero {x : Nat} (bound : x ≤ 1) (notOne : x ≠ 1) : x = 0 := by omega\n\n";
 function tree(nodes,f){if(nodes.length===1)return nodes[0];const half=nodes.length>>1;return f(tree(nodes.slice(0,half),f),tree(nodes.slice(half),f));}
 function sum(xs){return !xs.length?"0":tree(xs,(a,b)=>"("+a+" + "+b+")");}
 for(let gno=0;gno<graphs.length;gno++){
 const g=graphs[gno],pr=certificates[gno].proof,P=g.pairOrder,n=P.length;const varx=i=>"x"+i;
 const variables=P.map((_,i)=>varx(i)),args=variables.join(" "),total=sum(variables);
 const cuts=[...P.map((p,i)=>({terms:[i],cap:1})),...g.edges.map(t=>({terms:P.map((p,i)=>(p&t)===p?i:-1).filter(i=>i>=0),cap:2}))];
 const cutName=i=>i<n?"b"+i:"t"+(i-n),left=i=>sum(cuts[i].terms.map(varx));
 let id=0,k=0,aux="";
 function parse(path,indent){
  const node=pr[k++],prefix=" ".repeat(indent),yes="z"+path.length;
  if(node.split!==undefined){
    const v=varx(node.split),next=indent+2,rest=(v,mode)=>parse(path.concat([[node.split,v,mode]]),next);
    return prefix+"by_cases "+yes+" : "+v+" = 1\n"+prefix+"·\n"+rest(1,yes)+prefix+"·\n"+prefix+"  have "+yes+"n : "+v+" = 0 := boundedZero b"+node.split+" "+yes+"\n"+rest(0,yes+"n");
  }
  if(!node.w)throw Error("unexpected leaf type");
  id++;const name="layer"+(gno+1)+"leaf"+id,d=node.d,coeff=Array(n).fill(0);let cost=0;
  for(const [i,w] of node.w){for(const j of cuts[i].terms)coeff[j]+=w;cost+=w*cuts[i].cap;}
  const fixed=new Map(path.map(([i,v])=>[i,v]));let plus=0,minus=0;const surplus=[];
  for(let j=0;j<n;j++){const extra=coeff[j]-d;
   if(fixed.has(j)){if(fixed.get(j)===1){if(extra>=0)plus+=extra;else minus-=extra;}}
   else {if(extra<0)throw Error("invalid covering charge");if(extra>0)surplus.push(extra+"*"+varx(j));}
  }
  if(d*22+plus<=cost+minus)throw Error("invalid cost");
  const aggregate=sum(node.w.map(([i,w])=>w+"*"+left(i)));
  const aggProof=tree(node.w.map(([i,w])=>"(Nat.mul_le_mul_left "+w+" "+cutName(i)+")"),(a,b)=>"(Nat.add_le_add "+a+" "+b+")");
  const args0=path.map(([j,v],p)=>"(a"+p+" : "+varx(j)+" = "+v+")").join(" ");
  aux+="private theorem "+name+" ("+args+" : Nat)\n    (size : "+total+" = 22)\n    "+args0+"\n    (charge : "+aggregate+" ≤ "+cost+") : False := by\n";
  aux+="  have identity : "+d+"*"+total+" + "+sum(surplus)+" + "+plus+" = "+aggregate+" + "+minus+" := by omega\n  rw [size] at identity\n  omega\n\n";
  return prefix+"exact "+name+" "+args+" size "+path.map(p=>p[2]).join(" ")+" "+aggProof+"\n";
 }
 const script=parse([],2);
 if(k!==pr.length)throw Error("unconsumed tree");
 result+=aux+"-- New-link pair masks in variable order: "+P.join(" ")+"\ntheorem parent"+(gno+1)+" ("+args+" : Nat)\n    (size : "+total+" = 22)\n";
 for(let i=0;i<cuts.length;i++)result+="    ("+cutName(i)+" : "+left(i)+" ≤ "+cuts[i].cap+")\n";
 result+="    : False := by\n"+script+"\n#print axioms parent"+(gno+1)+"\n\n";
 }
 return result+"end FleetHelpers.UncoveredPairTerminal\n";
}
const fs=require("node:fs");
const path=require("node:path");
const data=JSON.parse(fs.readFileSync(path.join(__dirname,"certificates.json"),"utf8"));
process.stdout.write(makeTerminalLean(data.parents,data.certificates));
