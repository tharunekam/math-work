function checkTerminalSource(text,packet) {
  const rows=packet.selected,columns=packet.variables;
  const data=text.split("\n"),expectedByRow=rows.map(r=>new Map(r.terms));
  let seenRows=0,seenColumns=0,blocks=0,checks=0,subtotal=0n,grand=0n;
  for(const line of data){
    let m=line.match(/^  ⟨(\d+), (\d+), (-?\d+)⟩/);
    if(m){const i=Number(m[1]);if(i!==seenRows++||rows[i].multiplier!==Number(m[2])||rows[i].rhs!==Number(m[3]))throw Error("Row metadata mismatch");continue;}
    m=line.match(/^    ⟨(\d+), \[([^\]]*)\]⟩/);
    if(m){
      const j=Number(m[1]),coeff=m[2].split(", ").map(Number);
      if(j!==seenColumns++||coeff.length!==rows.length)throw Error("Column metadata mismatch");
      let a=0n;
      for(let r=0;r<rows.length;r++){
        if(coeff[r]!== (expectedByRow[r].get(j)||0))throw Error("Wrong coefficient "+r+"/"+j);
        a+=BigInt(coeff[r])*BigInt(rows[r].multiplier);checks++;
      }
      if(a<0n)subtotal+=a;continue;
    }
    m=line.match(/^  lower := (-?\d+)$/);
    if(m){if(BigInt(m[1])!==subtotal)throw Error("Block total mismatch");grand+=subtotal;subtotal=0n;blocks++;}
  }
  if(seenRows!==rows.length||seenColumns!==columns||checks!==rows.length*columns||blocks!==Math.ceil(columns/16))throw Error("Incomplete source");
  if(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(text))throw Error("Unexpected proof token");
  return {rows:seenRows,columns:seenColumns,coefficientChecks:checks,blocks,boxLower:String(grand)};
}
module.exports={checkTerminalSource};
