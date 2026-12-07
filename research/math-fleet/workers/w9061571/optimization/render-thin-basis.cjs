"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
function makeThinVariant(base, witness, offsets) {
  const q = (x) => {if (!x) throw Error("unexpected pinned source layout")};
  const gcd = (a,b) => {while(b){const d=a%b;a=b;b=d}return a};
  const shift = y => {let value=0;for(let i=0;i<y;i++)if(gcd(i,y)===1)value++;return y*value};
  const groups=[];let g=[];
  for(const y of witness){g.push(y);const work=g.reduce((sum,a)=>sum+a,0);if(g.length>=16||work>=5000){groups.push(g);g=[]}}
  if(g.length)groups.push(g);
  const block=groups.map((g,i)=>[
    "def ys"+i+" : List ℕ := ["+g.join(", ")+"]",
    "def shifts"+i+" : List ℕ := ["+g.map(shift).join(", ")+"]",
    "private theorem shifts"+i+"_eq : ys"+i+".map (fun y => y * cop y y) = shifts"+i+" := by decide +kernel"
  ].join("\n")).join("\n\n")+"\n\n";
  const defs=block+"def YS : List ℕ := "+groups.map((_,i)=>"ys"+i).join(" ++ ")+"\n"+
    "def SHIFTS : List ℕ := "+groups.map((_,i)=>"shifts"+i).join(" ++ ")+"\n"+
    "private theorem YS_pos : ∀ y ∈ YS, 0 < y := by decide +kernel\n"+
    "private theorem SHIFTS_eq : YS.map (fun y => y * cop y y) = SHIFTS := by\n"+
    "  simp only [YS, SHIFTS, List.map_append, "+groups.map((_,i)=>"shifts"+i+"_eq").join(", ")+"]\n\n";
  const left=base.indexOf("def ys0 :"),right=base.indexOf("noncomputable def Bx");
  q(left>0&&right>left);base=base.slice(0,left)+defs+base.slice(right);
  const segments=[],wordCount=1+Math.floor(offsets[offsets.length-1]/8192);
  let nSeg=0,maxWidth=0,maxChunkDigits=0;
  for(let j=0;j<wordCount;j++){
    const pos=offsets.filter(i=>Math.floor(i/8192)===j).map(i=>i%8192),parts=[];
    for(let p=0;p<pos.length;p+=64){
      const small=pos.slice(p,p+64),offset=small[0],gaps=small.map((x,i)=>i?x-small[i-1]-1:0);
      const w=Math.max(1,Math.ceil(Math.log2(1+Math.max(...gaps))));
      let payload=0n;for(let i=0;i<gaps.length;i++)payload|=BigInt(gaps[i])<<BigInt(i*w);
      const mask=(1n<<BigInt(w))-1n;let decoded=0n,truth=0n;
      for(let i=gaps.length-1;i>=0;i--)decoded=((decoded<<1n)|1n)<<((payload>>BigInt(i*w))&mask);
      for(const i of small)truth|=1n<<BigInt(i-offset);
      q(truth===decoded);nSeg++;maxWidth=Math.max(w,maxWidth);maxChunkDigits=Math.max(maxChunkDigits,payload.toString(16).length);
      parts.push("(unpackBasis "+w+" "+gaps.length+" 0x"+payload.toString(16)+" <<< "+offset+")");
    }
    segments.push(parts.length?"("+parts.join(" ||| ")+")":"0");
  }
  const bstart=base.indexOf("noncomputable def B :"),bend=base.indexOf("def clippedShift",bstart);q(bstart>0&&bend>bstart);
  const basis="private def unpackBasis (width : ℕ) : ℕ → ℕ → ℕ\n"+
    "  | 0, _ => 0\n  | k + 1, word =>\n"+
    "    (((unpackBasis width k (word >>> width)) <<< 1) ||| 1) <<< (word &&& (2^width-1))\n\n"+
    "noncomputable def B : ℕ :=\n  List.rec 0 (fun word _ rest => word ||| (rest <<< 8192))\n    ("+
    segments.join(" ::\n     ")+" :: [])\n\n"+
    "private theorem B_eq : (orSh Bx SHIFTS) &&& B = B := by decide +kernel\n\n";
  base=base.slice(0,bstart)+basis+base.slice(bend);
  q(base.includes("rw [← B_eq, Nat.testBit_and, Bool.and_eq_true, ← SHIFTS_eq] at h"));
  q(base.includes("theorem OMA.solution : OMA.R_oeis_a262982_R2.H1"));
  return {source:base,groups:groups.length,largestBlockSum:Math.max(...groups.map(g=>g.reduce((a,b)=>a+b,0))),segments:nSeg,maxWidth,maxChunkDigits};
}
const [original,rows,bitmap,output]=process.argv.slice(2);
if(!output)throw Error("Usage: node render-thin-basis.cjs ORIGINAL.lean REDUCED.json BITMAP.bin OUTPUT.lean");
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const input=fs.readFileSync(original),bits=fs.readFileSync(bitmap);
if(sha(input)!=="6fabe5e3da35ec3b96fb4319008e141110b29b1317ee40448bf03a454aa6842f"||sha(bits)!=="2db7b0066af0077245dc3ede4c7491072866968d02a5ced31376618476ad727f")throw Error("Pinned input changed");
const ys=JSON.parse(fs.readFileSync(rows,"utf8")).witnesses,ks=[];
for(let k=0;k<=1000000;k++)if(bits[k>>3]&(1<<(k&7)))ks.push(k);
if(ys.length!==353||ks.length!==6908)throw Error("Wrong certificate counts");
const result=makeThinVariant(input.toString("utf8"),ys,ks);
const data=Buffer.from(result.source,"utf8");
if(sha(data)!=="b36d79016984be044798b255a832ac980360e8369c4b493235d42ef7096b550e"||data.length!==54155)throw Error("Unexpected candidate source");
fs.writeFileSync(output,data);
console.log(JSON.stringify({bytes:data.length,sha256:sha(data),groups:result.groups,segments:result.segments,maximum_gap_field_width:result.maxWidth,maximum_literal_hex_digits:result.maxChunkDigits,registered_checker_status:"unverified optional variant"}));
