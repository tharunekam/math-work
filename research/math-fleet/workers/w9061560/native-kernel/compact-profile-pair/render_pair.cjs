"use strict";

function compressBoardProof(files,profile){
 const prefix=profile===12?"P80Fast":"LastEvenBlue",mask=(1n<<218n)-1n;
 const bit=i=>1n<<BigInt(i),same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const need=(b,s)=>{if(!b)throw Error(s)};
 const addRed=([blue,mirror,twice,even,odd],x)=>{
   const pivot=2*x-217,m=pivot>=0?mirror<<BigInt(pivot):mirror>>BigInt(-pivot);
   const halves=x%2===0?even<<BigInt(x/2):odd<<BigInt((x+1)/2);
   const bans=(m|(twice>>BigInt(x))|halves)&(mask^bit(x));
   return[blue|bans,mirror|bit(217-x),twice|bit(2*x),x%2===0?even|bit(x/2):even,x%2===1?odd|bit((x-1)/2):odd];
 };
 const putBlue=(state,x)=>[state[0]|bit(x),...state.slice(1)];
 const nodes=new Map(), refs=new Map(),counts={explicit_nodes:0,branches:0,ground_checks:0,checked_windows:0,max_relative_path:0,unreachable:0};
 const stem=profile===12?"0x2000000000000000000000000002082000055555500000000000000":"0x2000000000000000000000000002082000555555500000000000000";
 const reds=profile===12?[108,110,80]:[108,110],redMask=reds.reduce((m,x)=>m|bit(x),0n);
 function parse(line){
  const s=line.replaceAll("(by decide +kernel)"," KP ").replaceAll("(by decide)"," DP ");
  const t=s.match(/\(|\)|0x[0-9a-f]+|node\d+|branch|Indexed\.check|check|KP|DP|\d+/g);need(t&&t.join("")===s.replace(/\s/g,""),"unexpected source term");
  let i=0;
  function term(){
   const a=t[i++];
   if(a==="("){const v=term();need(t[i++]===")","parenthesis");return v}
   if(a==="branch"){const x=Number(t[i++]);need(x>=0&&x<218&&t[i++]==="DP","bound");return{t:"branch",x,l:term(),r:term()}}
   if(a==="check"||a==="Indexed.check"){const indexed=a==="Indexed.check",depth=Number(t[i++]),code=t[i++];need(depth>0&&t[i++]==="KP","kernel equality");return{t:"check",depth,code,indexed}}
   need(/^node\d+$/.test(a),"source reference");return{t:"ref",n:Number(a.slice(4))};
  }const expr=term();need(i===t.length,"trailing expression");return expr;
 }
 let oldBytes=0;
 for(const [name,s]of Object.entries(files).sort(([x],[y])=>x.localeCompare(y))){
  if(!(profile===12?/^P80FastW\d+\.lean$/:/^LastEvenBlueL\d+S\d+\.lean$/).test(name))continue;
  oldBytes+=s.length;
  for(const m of s.matchAll(/theorem node(\d+) : Dead ⟨([^⟩]+)⟩ :=\s*\n\s*([^\n]+)/g)){
   const n=Number(m[1]);need(!nodes.has(n),"repeated node");
   nodes.set(n,{state:m[2].split(",").map(BigInt),expr:parse(m[3])});
  }
 }
 const root=reds.reduceRight((s,x)=>addRed(s,x),[BigInt(stem),0n,0n,0n,0n]), order=[], proofs=[];
 function groundIndexed(board,fuel,code){
   const tape=BigInt(code),window=[],record=i=>Number((tape>>BigInt(20*i))&1048575n);
   function visit(s,h,i){
     need(h>0&&i>=0&&i<=5000,"invalid original indexed address or fuel");
     const v=record(i),w=v&4095,a=w&255,delta=(w>>8)+1;
     need(a+14*delta<218,"invalid indexed window");
     window.push(w);let p=i+1,rest=s;
     for(let j=0;j<15;j++){const x=a+j*delta;if(rest[0]&bit(x))continue;
       visit(addRed(rest,x),h-1,p);rest=putBlue(rest,x);p+=record(p)>>12;
     }
   }
   visit(board,fuel,0);let result=0n;for(let i=window.length-1;i>=0;i--)result=(result<<12n)|BigInt(window[i]);
   return result<4096n?result.toString():"0x"+result.toString(16);
 }
 function ground(s,d,code){
  let i=0;const tape=BigInt(code);
  function walk(board,h){
    need(h>0,"exhausted exact finite tree");const w=Number((tape>>BigInt(12*i++))&4095n), a=w&255,delta=(w>>8)+1;
    need(a+14*delta<218,"illegal original progression");
    counts.checked_windows++;let rest=board;
    for(let j=0;j<15;j++){const x=a+j*delta;if(rest[0]&bit(x))continue;walk(addRed(rest,x),h-1);rest=putBlue(rest,x);}
  }
  walk(s,d);need((tape>>BigInt(12*i))===0n,"unused nonzero packed words");
 }
 const stateName=n=>"board"+n,nodeName=n=>"node"+n;
 function go(n,state,parent,path){
   const row=nodes.get(n);need(row&&same(row.state,state),"original five-mask mismatch at "+n);
   if(refs.has(n))return;refs.set(n,true);counts.explicit_nodes++;counts.max_relative_path=Math.max(counts.max_relative_path,path.length);
   let rhs=parent===null?"boot "+stem+" ["+reds.join(",")+"]":stateName(parent);
   for(const [red,x]of path)rhs=(red?"addRed":"putBlue")+" ("+rhs+") "+x;
   order.push("private def "+stateName(n)+" : Board := "+rhs);
   function expression(t,s,steps){
     if(t.t==="ref"){go(t.n,s,n,steps);return nodeName(t.n)}
     if(t.t==="check"){counts.ground_checks++; const code=t.indexed?groundIndexed(s,t.depth,t.code):t.code; ground(s,t.depth,code);return "(finish "+t.depth+" "+code+")";}
     counts.branches++;return "(both "+t.x+" "+expression(t.l,addRed(s,t.x),[...steps,[true,t.x]])+" "+expression(t.r,putBlue(s,t.x),[...steps,[false,t.x]])+")";
   }
   const term=expression(row.expr,state,[]);proofs.push("private theorem "+nodeName(n)+" : Dead "+stateName(n)+" :=\n  "+term);
 }
 go(0,root,null,[]);counts.unreachable=nodes.size-refs.size;need(counts.unreachable===0,"detached original proof");
 const head=`prelude
import FastWindowProof
namespace OMA.W315FirstRed.Window.Fast.${prefix}Compact
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem finish (fuel tape : Nat) {s : Board}
    (h : (walk (packedWord tape) fuel s 0).1 = true := by decide +kernel) : Dead s :=
  check fuel tape h

private theorem both (x : Nat) {s : Board} (red : Dead (addRed s x))
    (blue : Dead (putBlue s x)) (hx : x < 218 := by decide) : Dead s :=
  branch x hx red blue

`;
 const tail=`\ntheorem closed : OMA.W315FirstRed.ClosedState 218 (0x${redMask.toString(16)},${stem}) :=\n  close _ _ [${reds.join(",")}] (by decide +kernel) node0\n\n#print axioms closed\nend OMA.W315FirstRed.Window.Fast.${prefix}Compact\n`;
 const source=head+order.join("\n")+"\n\n"+proofs.join("\n")+"\n"+tail;
 return{source,stats:{...counts,original_bank_module_characters:oldBytes,compact_characters:source.length}};
}

function groupBoardProof(source,budget=3500){
 const board=new Map(),body=new Map();
 for(const m of source.matchAll(/^private def board(\d+) : Board := (.+)$/gm))board.set(+m[1],m[2]);
 for(const m of source.matchAll(/^private theorem node(\d+) : Dead board\d+ :=\n  (.+)$/gm))body.set(+m[1],m[2]);
 const fail=(b,s)=>{if(!b)throw Error(s)};fail(board.size===body.size,"incomplete proof declarations");
 const saved=new Set(),seen=new Set(),bySize={};
 function select(n){
  fail(!seen.has(n),"this contraction requires a tree");seen.add(n);
  const expr=body.get(n);let cost=expr.length;
  for(const ref of expr.matchAll(/\bnode(\d+)\b/g))cost+=select(+ref[1]);
  if(n===0||cost>=budget){saved.add(n);bySize[n]=cost;return 0}return cost;
 }select(0);fail(seen.size===body.size,"unvisited original declaration");
 function expandBoard(expr){
   return expr.replace(/\bboard(\d+)\b/g,(token,n)=>saved.has(+n)?token:"("+expandBoard(board.get(+n))+")");
 }
 function expandProof(n){
   return body.get(n).replace(/\bnode(\d+)\b/g,(token,index)=>saved.has(+index)?token:expandProof(+index));
 }
 const defs=[],proofs=[];
 for(const [n,s]of board)if(saved.has(n))defs.push("private def board"+n+" : Board := "+expandBoard(s).replace(/\((board\d+)\)/g,"$1"));
 for(const [n]of body)if(saved.has(n))proofs.push("private theorem node"+n+" : Dead board"+n+" :=\n  "+expandProof(n));
 const start=source.slice(0,source.indexOf("private def board0 :")),end=source.slice(source.indexOf("\ntheorem closed :"));
 const revised=start+defs.join("\n")+"\n\n"+proofs.join("\n")+"\n"+end;
 return {source:revised,stats:{original_proofs:body.size,kept_proofs:saved.size,maximum_inlined_expression_chars:Math.max(...proofs.map(x=>x.length)),minimum_threshold:budget,bytes_ASCII_excluding_unicode_expansion:revised.length,original_branch_combinators:(source.match(/\(both /g)||[]).length,contracted_branch_combinators:(revised.match(/\(both /g)||[]).length,original_ground_guards:(source.match(/\(finish /g)||[]).length,contracted_ground_guards:(revised.match(/\(finish /g)||[]).length}};
}

function singleGeometricPair(original,first,last){
  const take=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x+1);if(x<0||y<0)throw Error(a+" .. "+b);return s.slice(x,y).trimEnd()+"\n";};
  const clean=s=>s.replace(/^prelude\n(?:import [^\n]+\n)+/,"").replace(/^#print axioms [^\n]+\n/gm,"").trim()+"\n";
  const f=original["FullChecker.lean"],w=original["WindowPairs.lean"],s=original["SeedRole3.lean"];
  let out=take(f,"prelude","macro \"by_contra\"")+`
/-!
# Two endpoint profiles for the ordinary 218-site board

The original Green P110 first-red decomposition fixes red sites 108 and 110
and blue sites 97, 103, 109 and 217. If the even sites from 56 through 78
are blue, the cases with red 80 or blue 82 have a forbidden progression.

The geometric tree checker follows the W9061560 finite-window construction.
The initial bit-mask interface follows Michael Siebert's checker as carried
by @minimumnz in the Green 14 first-red family.
-/
set_option exponentiation.threshold 1024
namespace OMA.W315FirstRed

`+take(f,"def Goal ","theorem shl_eq")+take(f,"theorem testBit_xor' ","theorem testBit_shl' ")+take(f,"def low ","def joinBits ")+take(f,"def AtBit ","theorem fact_or ")+take(f,"def ClosedState ","theorem active_step ")+"\nend OMA.W315FirstRed\n\n";
  out+=clean(original["ProgressionClauses.lean"])+"\n"+take(w,"namespace OMA.W315FirstRed.Window","def pairMask " )+"end OMA.W315FirstRed.Window\n\n";
  for(const n of["FastWindowGeometry.lean","FastWindowBoard.lean","FastWindowWalk.lean","FastWindowProof.lean"])out+=clean(original[n])+"\n";
  out+=clean(first)+"\n"+clean(last)+"\n"+clean(original["SeedMask.lean"])+"\n";
  out+="namespace OMA.W315FirstRed.SourceH3\n\n"+take(s,"def red4 ","def red5 ")+take(s,"def red6 ","theorem from_closed ");
  const hx=Array.from({length:12},(_,n)=>"(hblue ⟨"+n+", by decide⟩)").join(" ");
  out+=`\n/-- A forbidden red triple or blue progression of length fifteen in two complete H3 profiles. -/
theorem last_two_profiles (c : Nat → Bool)
    (e108 : c 108 = true) (e110 : c 110 = true)
    (e97 : c 97 = false) (e103 : c 103 = false) (e109 : c 109 = false) (e217 : c 217 = false)
    (hblue : ∀ j : Fin 12, c (56 + 2 * j.val) = false)
    (hend : c 80 = true ∨ c 82 = false) : Goal 218 c := by
  cases h80 : c 80 with
  | true =>
    exact goal4 OMA.W315FirstRed.Window.Fast.P80FastCompact.closed c
      e108 e110 e97 e103 e109 e217 ${hx} h80
  | false =>
    have h82 : c 82 = false := by
      rcases hend with red | blue
      · have impossible : false = true := h80.symm.trans red
        cases impossible
      · exact blue
    exact goal6 OMA.W315FirstRed.Window.Fast.LastEvenBlueCompact.closed c
      e108 e110 e97 e103 e109 e217 ${hx} h80 h82

#print axioms OMA.W315FirstRed.SourceH3.last_two_profiles
end OMA.W315FirstRed.SourceH3
`;
  return out;
}
if(typeof module!=="undefined"){
  module.exports={compressBoardProof,groupBoardProof,singleGeometricPair};
  if(require.main===module){
    const fs=require("node:fs"),path=require("node:path"),os=require("node:os"),cp=require("node:child_process"),crypto=require("node:crypto");
    const [archives,manifestPath,destination]=process.argv.slice(2);
    if(!destination)throw Error("Usage: node render_pair.cjs ARCHIVE_DIR MANIFEST OUTPUT.lean");
    const manifest=JSON.parse(fs.readFileSync(manifestPath,"utf8"));
    const sha=b=>crypto.createHash("sha256").update(b).digest("hex"),pieces={},libraries={};
    for(const p of [12,14]){
      const pin=manifest.input_archives[p],file=path.resolve(archives,pin.file);
      if(sha(fs.readFileSync(file))!==pin.sha256)throw Error("Wrong original profile archive "+p);
      const dir=fs.mkdtempSync(path.join(os.tmpdir(),"green-profile-"));
      try{
        cp.execFileSync("tar",["-xzf",file,"-C",dir]);
        const src=Object.fromEntries(fs.readdirSync(dir).filter(n=>n.endsWith(".lean")).map(n=>[n,fs.readFileSync(path.join(dir,n),"utf8")]));
        const compact=compressBoardProof(src,p),small=groupBoardProof(compact.source,3500);
        const want=manifest.profiles[p],measure=compact.stats;
        if(measure.checked_windows!==want.independently_checked_geometric_windows||
           measure.explicit_nodes!==want.verified_original_five_field_boards||
           measure.branches!==want.explicit_binary_branches||measure.ground_checks!==want.exact_ground_guards||
           small.stats.kept_proofs!==want.contracted_opaque_lemmas||
           small.stats.contracted_ground_guards!==measure.ground_checks||
           small.stats.contracted_branch_combinators!==measure.branches)throw Error("Original finite tree mismatch "+p);
        pieces[p]=small.source;libraries[p]=src;
        console.log(JSON.stringify({profile:p,original_declarations:measure.explicit_nodes,checked_windows:measure.checked_windows,contracted_lemmas:small.stats.kept_proofs}));
      }finally{fs.rmSync(dir,{recursive:true,force:true});}
    }
    const bytes=Buffer.from(singleGeometricPair(libraries[14],pieces[12],pieces[14]),"utf8");
    if(bytes.length!==manifest.source_bytes||bytes.length>524288||sha(bytes)!==manifest.source_sha256)throw Error("Single-source output disagrees");
    fs.writeFileSync(destination,bytes);
  }
}
