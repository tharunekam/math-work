"use strict";
function factorProof(source, maxLeaves = 6) {
  if (!Number.isSafeInteger(maxLeaves) || maxLeaves < 1) throw Error("Invalid segment size");
  const output=[], reports=[];
  const pattern=/set_option maxHeartbeats 0 in\nprivate theorem closed(\d+) : ClosedState 218 \(red\1, blue\1\) :=\n([\s\S]*?)(?=\n\nprivate theorem goal\1\b)/g;
  let pos=0;
  const nat=(literal)=>"0x"+literal.toString(16);
  for(const m of source.matchAll(pattern)){
    output.push(source.slice(pos,m.index));pos=m.index+m[0].length;
    const seed=m[1],exp=m[2];const red=BigInt(new RegExp("^def red"+seed+" : Nat := (0x[0-9a-f]+)$","m").exec(source)[1]),blue=BigInt(new RegExp("^def blue"+seed+" : Nat := (0x[0-9a-f]+)$","m").exec(source)[1]);
    let i=0;const tokens=/\s*(?:\(br (\d+)|\(chunk (\d+) (0x[0-9a-f]+)\)|(\)))/y;
    function token(){tokens.lastIndex=i;const t=tokens.exec(exp);if(!t)throw Error("Invalid source term at "+i);i=tokens.lastIndex;return t;}
    function read(){const start=i,t=token();if(t[2])return {type:"chunk",start,end:i,size:1,fuel:t[2],bits:t[3]};if(!t[1])throw Error("Expected branch");const at=Number(t[1]);if(at>=218)throw Error("Outside board");const l=read(),r=read();if(!token()[4])throw Error("Expected closing parenthesis");return{type:"br",start,end:i,at,l,r,size:l.size+r.size};}
    const root=read();if(exp.slice(i).trim())throw Error("Input not completely consumed");const blocks=[],positions=[];
    const option="set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
    function part(tree,redBits,blueBits,here){
      if(tree.size<=maxLeaves){const name="segment"+seed+"_"+blocks.length, original=exp.slice(tree.start,tree.end).trimStart();
        blocks.push(option+"private theorem "+name+" : ClosedState 218 ("+nat(redBits)+", "+nat(blueBits)+") :=\n"+original);
        positions.push({name,start:tree.start,end:tree.end,red:nat(redBits),blue:nat(blueBits),leaves:tree.size,branch_path:here});
        return name;
      }
      const mark=1n<<BigInt(tree.at);
      return "(br "+tree.at+" "+part(tree.l,redBits|mark,blueBits,here.concat([[tree.at,true]]))+" "+part(tree.r,redBits,blueBits|mark,here.concat([[tree.at,false]]))+")";
    }
    const top=part(root,red,blue,[]);
    if(positions.reduce((n,p)=>n+p.leaves,0)!==root.size)throw Error("Unequal packet count");
    for(const p of positions){
      let r=red,b=blue;for(const [j,c]of p.branch_path){if(c)r|=1n<<BigInt(j);else b|=1n<<BigInt(j);}
      if(nat(r)!==p.red||nat(b)!==p.blue)throw Error("Incorrect closed state");
      if(!blocks.find(s=>s.includes("theorem "+p.name+" :")&&s.endsWith(exp.slice(p.start,p.end).trimStart())))throw Error("Segment differs from original proof term");
    }
    const glued=top.replace(/segment\d+_\d+/g,name=>{const blk=positions.find(p=>p.name===name);if(!blk)throw Error("Unknown segment");return exp.slice(blk.start,blk.end).trimStart()});
    if(glued.replace(/\s/g,"")!==exp.replace(/\s/g,""))throw Error("Joining the segments changed the original term");
    blocks.push(option+"private theorem closed"+seed+" : ClosedState 218 (red"+seed+", blue"+seed+") :=\n"+top);
    output.push(blocks.join("\n\n"));reports.push({seed:Number(seed),packets:root.size,segments:positions.length,positions});
  }
  output.push(source.slice(pos));if(!reports.length)throw Error("No stock seed theorem found");
  return{source:output.join(""),seeds:reports};
}
if(require.main===module){const fs=require("node:fs"),result=factorProof(fs.readFileSync(process.argv[2],"utf8"),Number(process.argv[4]||6));if(Buffer.byteLength(result.source)>524288)throw Error("The source exceeds the submission limit");fs.writeFileSync(process.argv[3],result.source);console.log(JSON.stringify(result.seeds.map(s=>({seed:s.seed,packets:s.packets,segments:s.segments}))));}
module.exports=factorProof;
