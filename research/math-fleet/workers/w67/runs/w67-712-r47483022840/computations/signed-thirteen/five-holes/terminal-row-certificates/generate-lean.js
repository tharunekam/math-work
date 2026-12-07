function generateTerminalModule(packet, identity, expected) {
  const n=packet.variables,rows=packet.selected;
  const matrix=Array.from({length:n},()=>Array(rows.length).fill(0));
  let right=0n;
  for(const [r,row] of rows.entries()){
    if(!Number.isSafeInteger(row.multiplier)||row.multiplier<0)throw Error("Invalid weight");
    const seen=new Set();
    for(const [col,coeff] of row.terms){
      if(seen.has(col)||!Number.isInteger(col)||col<0||col>=n||!Number.isSafeInteger(coeff))throw Error("Invalid matrix coordinate");
      seen.add(col);matrix[col][r]=coeff;
    }
    right+=BigInt(row.multiplier)*BigInt(row.rhs);
  }
  const lowerByCol=matrix.map(column=>{
    const value=column.reduce((total,x,j)=>total+BigInt(x)*BigInt(rows[j].multiplier),0n);
    return value<0n?value:0n;
  });
  const lower=lowerByCol.reduce((a,b)=>a+b,0n);
  if(String(right)!==expected.rhs || String(lower)!==expected.lower || lower<=right)throw Error("Certificate gap mismatch");
  const lines=["prelude","import FleetHelpers.TerminalFiveHoleMatrix","",
    "namespace FleetHelpers.TerminalFiveHole"+identity,
    "open FleetHelpers.TerminalFiveHoleMatrix FleetHelpers.WordSampling","",
    "set_option maxRecDepth 8000","set_option maxHeartbeats 4000000","",
    "/-- Rows reproduced from the selected sparse certificate, in its original order. -/",
    "def rows : List Row := ["];
  rows.forEach((r,j)=>{lines.push("  -- Source row "+r.index+" ("+r.label+")","  ⟨"+[j,r.multiplier,r.rhs].join(", ")+"⟩"+(j+1===rows.length?"]":","));});
  const blocks=[];
  for(let offset=0;offset<n;offset+=16){
    const block="block"+String(blocks.length).padStart(3,"0"),end=Math.min(n,offset+16);
    const sum=lowerByCol.slice(offset,end).reduce((a,b)=>a+b,0n);
    blocks.push(block);
    lines.push("","def "+block+" : Block rows where","  columns := [");
    for(let j=offset;j<end;j++)lines.push("    ⟨"+j+", ["+matrix[j].join(", ")+"]⟩"+(j+1===end?"]":","));
    lines.push("  lower := "+sum,"  checked := by decide");
  }
  lines.push("","def blocks : List (Block rows) := [");
  for(let i=0;i<blocks.length;i+=8)lines.push("  "+blocks.slice(i,i+8).join(", ")+(i+8>=blocks.length?"]":","));
  lines.push("","theorem strictCertificate :",
    "    total rows (fun r => weight r * r.bound) < total blocks (fun b => b.lower) := by decide",
    "","/-- Exclusion for every positive integer denominator of the finite orbit average. -/",
    "theorem impossible (denominator : Int) (positive : 0 < denominator) (value : Nat → Int)",
    "    (box : ∀ c ∈ allColumns blocks, 0 ≤ value c.index ∧ value c.index ≤ denominator)",
    "    (bounds : ∀ r ∈ rows, total (allColumns blocks) (fun c => entry r c * value c.index) ≤",
    "      denominator * r.bound) : False :=",
    "  excludesAssignment rows blocks strictCertificate denominator positive value box bounds",
    "","#print axioms strictCertificate","#print axioms impossible","","end FleetHelpers.TerminalFiveHole"+identity,"");
  return {text:lines.join("\n"),columns:n,rows:rows.length,blocks:blocks.length,rhs:String(right),lower:String(lower),gap:String(lower-right)};
}
module.exports={generateTerminalModule};
