function quickJoin(input) {
 const rows=Array.from(input.matchAll(/^private theorem shifts(\d+)_eq : (.+) := by decide \+kernel$/gm),m=>[Number(m[1]),m[2]]);
 if(rows.length!==32||!rows.every(([i],j)=>i===j))throw Error("Unbound numeric premises");
 let s=input.replace(/^private theorem shifts\d+_eq : .+ := by decide \+kernel\n/gm,"");
 const idx=s.indexOf("private theorem join_shift_blocks");if(idx<0)throw Error("Missing exact repair");
 const record="structure CheckedShiftBlocks : Prop where\n"+rows.map(([i,p])=>"  row"+i+" : "+p).join("\n")+"\n\n";
 const start=s.slice(0,idx), tail=s.slice(idx).split("\n").map(line=>{
  if(/^private theorem joined_shifts_\d+ :/.test(line))return line.replace(" :", " (h : CheckedShiftBlocks) :");
  if(/^  join_shift_blocks \(/.test(line))return line.replace(/\bjoined_shifts_(\d+)\b/g,"(joined_shifts_$1 h)").replace(/\bshifts(\d+)_eq\b/g,"h.row$1");
  if(/^private theorem SHIFTS_eq :/.test(line))return line.replace("SHIFTS_eq :","SHIFTS_eq (h : CheckedShiftBlocks) :");
  if(line==="  joined_shifts_31")return "  joined_shifts_31 h";
  return line;
 }).join("\n");return start+record+tail;
}
if (typeof module === 'object') module.exports=quickJoin;
