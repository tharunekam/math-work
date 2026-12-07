"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
function repairShiftJoin(source){
 const start=source.indexOf("private theorem SHIFTS_eq :"),end=source.indexOf("noncomputable def Bx",start);
 if(start<0||end<start||!source.slice(start,end).includes("List.map_append, shifts0_eq"))throw Error("Unexpected original declaration");
 const phi="(fun y : ℕ => y * cop y y)";
 const helper="private theorem join_shift_blocks (xs ys xs' ys' : List ℕ)\n"+
 "    (hx : xs.map "+phi+" = xs')\n"+
 "    (hy : ys.map "+phi+" = ys') :\n"+
 "    (xs ++ ys).map "+phi+" = xs' ++ ys' := by\n"+
 "  rw [List.map_append, hx, hy]\n\n";
 const chunks=[];let yp="ys0",sp="shifts0",last="shifts0_eq";
 for(let i=1;i<32;i++){
  const y="ys"+i,t="shifts"+i,next="joined_shifts_"+i;
  // ++ is infixl:65 in pinned Lean Init.Notation.
  const ys=yp+" ++ "+y,ss=sp+" ++ "+t;
  chunks.push("private theorem "+next+" :\n"+
    "    ("+ys+").map "+phi+" =\n"+
    "      "+ss+" :=\n"+
    "  join_shift_blocks ("+yp+") "+y+" ("+sp+") "+t+" "+last+" shifts"+i+"_eq\n\n");
  yp=ys;sp=ss;last=next;
 }
 const final="private theorem SHIFTS_eq : YS.map "+phi+" = SHIFTS :=\n  "+last+"\n\n";
 return source.slice(0,start)+helper+chunks.join("")+final+source.slice(end);
}
const input=fs.readFileSync(process.argv[2]);
const git=b=>crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
if(git(input)!=="d0b864c5c151f98f47c9157d6e9629d2f0e6b6c8")throw Error("Wrong original proof");
const out=Buffer.from(repairShiftJoin(input.toString("utf8")),"utf8");
if(git(out)!=="59d63585ecfe816824d707f33327647bb5a3e7c6")throw Error("Wrong fixed proof");
fs.writeFileSync(process.argv[3],out);
