"use strict";
function assemblePredicted(source,forced){
 const regs=new Set();let max=0;
 for(const [idx,tag]of forced.selected){
   if(tag<0||tag>61||regs.has(idx))throw Error("Invalid exception");
   regs.add(idx);max=Math.max(max,idx);
 }
 const cols=Array.from({length:Math.floor(max/256)+1},()=>[]);
 for(const [i,t]of forced.selected)cols[i>>8].push((i%256)|((t+1)<<8));
 const words=cols.map(col=>col.reduceRight((a,d)=>a*16384n+BigInt(d),0n));
 for(let i=0;i<278368;i++){
   let n=words[i>>8]??0n,v=0;while(n>0n){const k=Number(n%256n);if(k===i%256){v=Number(n/256n%64n);break}if(k>i%256)break;n/=16384n}
   if(regs.has(i)!==(v!==0))throw Error("Missing encoded rank "+i);
 }
 for(const [i,t] of forced.selected){
  let n=words[i>>8];while(Number(n%256n)<i%256)n/=16384n;
  if(Number(n%256n)!==i%256||Number(n/256n%64n)!==t+1)throw Error("Corrupt rank "+i);
 }
 const sparse=indices=>{
   if(!indices.length||indices.every(i=>words[i]===0n))return "(rankWord 0)";
   if(indices.length===1)return "(rankWord 0x"+words[indices[0]].toString(16)+")";
   return "(rankBranch "+sparse(indices.filter((_,i)=>i%2===0))+" "+sparse(indices.filter((_,i)=>i%2===1))+")";
 };
 let declaration=`private abbrev rankWord := Bytes.word
private abbrev rankBranch := Bytes.branch

/- Recorded cutoff ranks for the positive rows, explicit price vectors and the
exceptional zero rows. Every resulting price and edge passes the same checker. -/
private def ranks : Bytes :=
  ${sparse(words.map((_,i)=>i))}

private def rankInWord (offset : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n=0 then 0
    else if offset=n%256 then (n/256)%64
    else if offset<n%256 then 0
    else rankInWord offset fuel (n/16384)

private def recordedRank (i : ℕ) : ℕ :=
  rankInWord (i%256) 256 (getWord ranks (i/256))

private def firstAdmissible (atRank : ℕ → Charges) (D K : ℕ) : ℕ → ℕ → Charges
  | 0, _ => atRank 0
  | fuel+1, rank =>
    let q := atRank rank
    if MathFleet.W406.PositiveNat.budget 0 D K
        ⟨q.cutoff,q.horizon,q.exponent,q.denominator,q.rate,q.numerators⟩ then q
    else firstAdmissible atRank D K fuel (rank+1)

`;
 const row0=source.indexOf('/-- Decode one nonterminal row.'),row1=source.indexOf('def rowWith',row0),prices0=source.indexOf('  let (rate,a) := match x.literal',row1),oldfinal=source.indexOf('  (⟨z,H,exponent z',prices0),rowend=source.indexOf('\n\nend ',oldfinal);
 if([row0,row1,prices0,oldfinal,rowend].some(i=>i<0))throw Error("Missing row bodies");
 let before=source.slice(row1,prices0).replace('  let (z,afterBit) := decodeZ packet b c parentZ H xs r.bit\n','');
 let around=source.slice(prices0,oldfinal).trimEnd().split('\n').map(l=>'  '+l).join('\n');
 let row=before+'  let priceAt := fun (z : ℕ) =>\n'+around+'\n    (⟨z,H,exponent z,scale,rate,a⟩ : Charges)\n'+
 `  let rank := recordedRank pos.index
  let selected := if rank=0 then
      firstAdmissible (fun j => priceAt (cutoffAfter b c H j xs)) D (twice/2) 13 0
    else
      let tag := rank-1
      let z := if tag=0 then b+1 else if tag=1 then H else if tag=2 then parentZ
        else cutoffAfter b c H (tag-2) xs
      priceAt z
  (selected,r)`;
 let out=source.slice(0,row0)+declaration+'/-- Recover one numerical witness for the mixed certificate. -/\n'+row+source.slice(rowend);
 const page=out.indexOf('def firstPage : Packet :=');
 const root=out.indexOf('def packet : Packet :=',page);
 if(page<0||root<0)throw Error('Missing complete numeric packet');
 for(const marker of ['def firstPage : Packet :=','def packet : Packet :=']){
   const at=out.indexOf(marker,page),lb=out.indexOf('⟨',at),comma=out.indexOf(',',lb);
   out=out.slice(0,lb+1)+'.word 0'+out.slice(comma);
 }
 const trim=(start,end)=>{const a=out.indexOf(start),b=out.indexOf(end,a);if(a<0||b<a)throw Error('Missing old decoder');out=out.slice(0,a)+out.slice(b)};
 trim('private def readSymbol (s : Bytes)','private def varint');
 trim('private def decodeZ (p : Packet)','private def lookupPrice');
 out=out.replace('/- Decode the Huffman cutoff stream and the sparse integer price exceptions for 43 to 47.\nThe decoder supplies numerical witnesses to a separate proof checker. -/','/- Decode sparse integer price data for the 43 to 47 certificate. -/');
 out=out.replace('/- Numeral blocks for the complete successor-rank and sparse-price streams. -/','/- Numeral blocks for the sparse price exceptions. -/');
 out=out.replace('The bit and exception\nreaders use a single 512-byte word each.','The local price data occupy a single 512-byte word.');
 if(out.includes('decodeZ ')||out.includes('firstPage.cut')||/0<m ∧/.test(out))throw Error("Old input still used");
 return out;
}
module.exports={assemblePredicted};
