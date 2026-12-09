"use strict";

const fs = require("node:fs");

function decode(source, type, root) {
  const definitions = new Map();
  const declaration = new RegExp("private def (\\w+) : "+type+" :=\\s*([\\s\\S]*?)(?=\\n\\n|$)", "g");
  const arity = {cover:2, matching:6, triangleEdge:5, four:4, cycle:5};
  for (const match of source.matchAll(declaration)) {
    const tokens = match[2].match(/\.\w+|\w+|[()\[\],]/g);
    let i=0;
    function take(t) {
      if(tokens[i++]!==t) throw Error("expected "+t+" in "+match[1]);
    }
    function expr() {
      const first=tokens[i++];
      if (first!=="(") {
        if (!definitions.has(first)) throw Error("unknown reference "+first);
        return definitions.get(first);
      }
      const op=tokens[i++].slice(1);
      let node;
      if(op==="fork") node={op, k:Number(tokens[i++]), no:expr(), yes:expr()};
      else if(op==="leaf"||op==="direct") node=expr();
      else if(op==="renumber"){
        take("[");const v=[];
        while(tokens[i]!=="]"){v.push(Number(tokens[i++]));if(tokens[i]===",") i++;}
        take("]");node={op,v};
      }else{
        if(!Object.hasOwn(arity,op)) throw Error("unknown node "+op);
        const v=Array.from({length:arity[op]},()=>Number(tokens[i++]));
        node={op,v};
      }
      take(")");
      return node;
    }
    const value=expr();
    if(i!==tokens.length) throw Error("trailing term in "+match[1]);
    definitions.set(match[1],value);
  }
  if(!definitions.has(root)) throw Error("missing "+root);
  return definitions.get(root);
}

const edge=(a,b)=>Math.max(a,b)*(Math.max(a,b)-1)/2+Math.min(a,b);
const vertices=Array.from({length:8},(_,i)=>i);
const edges=vertices.flatMap(b=>vertices.slice(0,b).map(a=>[a,b]));
const full=(1<<28)-1;
const bit=(a,b)=>1<<edge(a,b);
const pop=x=>{let n=0; for(;x;x&=x-1)n++;return n;};

function literals({op,v}) {
  if(new Set(v).size!==v.length||v.some(i=>!Number.isInteger(i)||i<0||i>7))
    throw Error("invalid vertex list");
  let pos=0,neg=0;
  const join=(i,j)=>{pos|=bit(v[i],v[j]);};
  if(op==="cover") {
    for(const [a,b] of edges) if(!v.includes(a)&&!v.includes(b)) neg|=bit(a,b);
  }else if(op==="matching") {
    join(0,1);join(2,3);join(4,5);
  }else if(op==="triangleEdge") {
    join(0,1);join(1,2);join(2,0);join(3,4);
  }else if(op==="four") {
    for(let j=0;j<4;j++)for(let i=0;i<j;i++)join(i,j);
  }else if(op==="cycle") {
    for(let i=0;i<5;i++)join(i,(i+1)%5);
    neg=full^pos;
  }else throw Error("unknown outcome "+op);
  return [pos,neg];
}

function validate(normal,first) {
  const totals={};
  const structural={normalizedNodes:0,setupNodes:0};
  function visit(node,yes,no,stage,order) {
    if(yes&no) return;
    if(node.op==="fork"){
      const [a,b]=edges[node.k];
      const k=bit(order[a],order[b]);
      if(!(yes&k))visit(node.no,yes,no|k,stage,order);
      if(!(no&k))visit(node.yes,yes|k,no,stage,order);
    }else if(node.op==="renumber"){
      if(stage!=="setup"||new Set(node.v).size!==8||
        !vertices.every(x=>node.v.includes(x))) throw Error("invalid first-stage permutation");
      const [a,b,c,d,...outside]=node.v;
      if(!(yes&bit(a,b))||!(yes&bit(c,d)))throw Error("missing matching");
      for(let j=0;j<4;j++)for(let i=0;i<j;i++)
        if(!(no&bit(outside[i],outside[j])))throw Error("missing outside constraint");
      visit(normal,yes,no,"normalized",node.v);
    }else{
      const [p,n]=literals({op:node.op,v:node.v.map(i=>order[i])});
      if((yes&p)!==p||(no&n)!==n) throw Error("unproved outcome "+node.op);
      totals[node.op]=(totals[node.op]||0)+2**(28-pop(yes|no));
    }
  }
  function count(t){return t.op==="fork"?1+count(t.no)+count(t.yes):1;}
  structural.normalizedNodes=count(normal);structural.setupNodes=count(first);
  visit(first,0,0,"setup",vertices);
  const labelled=Object.values(totals).reduce((a,b)=>a+b,0);
  if(labelled!==2**28||totals.cycle!==672)throw Error("coverage mismatch "+JSON.stringify(totals));
  return {structural,labelled,mutually_exclusive_first_witness_counts:totals,
    exceptional_graphs:totals.cycle,expected_labelled_five_cycles:(56*24)/2};
}

function run(normalSource,setupSource) {
  return validate(decode(normalSource,"Tree","certificate"),decode(setupSource,"Setup","allGraphs"));
}
if(require.main===module){
  const directory=process.argv[2]||__dirname;
  const result=run(fs.readFileSync(directory+"/EightGraph.lean","utf8"),
    fs.readFileSync(directory+"/AllEightGraphs.lean","utf8"));
  console.log(JSON.stringify(result,null,2));
}
module.exports={run};
