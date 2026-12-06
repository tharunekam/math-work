"use strict";
function buildTagged(source) {
  const pi=[0],primes=[];
  for(let n=1;n<=3840;n++){
    let isPrime=n>1;
    for(let d=2;isPrime&&d*d<=n;d++)if(n%d===0)isPrime=false;
    pi[n]=pi[n-1]+Number(isPrime);if(isPrime)primes.push(n);
  }
  const packets=[];
  for(let i=0;i<1920;i+=128){
    let bits=0n;
    for(let j=0;j<128;j++)bits|=BigInt(pi[2*(i+j)+1])<<BigInt(10*j);
    packets.push("0x"+bits.toString(16));
  }
  function select(lo,hi){
    if(hi-lo===1)return packets[lo];
    const mid=(lo+hi)>>1;
    return "(if i < "+mid+" then "+select(lo,mid)+" else "+select(mid,hi)+")";
  }
  for(let n=0;n<3840;n++){
    const i=Math.max(0,Math.floor((n-1)/2));
    const v=n===2?1:Number((BigInt(packets[Math.floor(i/128)])>>BigInt(10*(i%128)))%1024n);
    if(v!==pi[n])throw Error("odd table mismatch at "+n);
  }
  const a=source.indexOf("private def tinyPacket (i : ℕ) : ℕ :="),b=source.indexOf("private def checkTiny",a);
  if(a<0||b<a)throw Error("original table missing");
  const small="private def tinyPacket (i : ℕ) : ℕ := "+select(0,packets.length)+"\n"+
    "private def tiny (n : ℕ) : ℕ :=\n  if n=2 then 1 else\n    let j := (n-1)/2\n    (tinyPacket (j/128) >>> (10*(j%128))) % 1024\n";
  source=source.slice(0,a)+small+source.slice(b);
  const start=source.indexOf("namespace W854.MeisselRough"),end=source.indexOf("end W854.MeisselRough",start);
  const input=source.slice(start,end),targets=[...input.matchAll(/^theorem rough_(\d+) : roughFor WheelTableA10425.fast (\d+) (\d+) = (\d+)/gm)].map(m=>m.slice(1).map(Number));
  if(targets.length!==64||targets.some(([name,x])=>name!==x))throw Error("wrong rough obligations");
  const max=Math.max(...targets.map(r=>r[2])),ps=primes.filter(p=>p<=max).reverse();
  const helpers=`namespace TaggedPhi
private abbrev Row := ℕ × ℕ × ℕ
private def tag (p : ℕ) : Row := (p,WheelTableA10425.fast p,(p+1)^2)
private def phi : List Row → ℕ → ℕ
  | [], t => t
  | r :: rs, t =>
    if r.1=13 then ShortPeriod30030.wheel t else if t<r.1 then (if t=0 then 0 else 1) else
    if t<r.2.2 then 1+WheelTableA10425.fast t-r.2.1 else phi rs t - phi rs (t/r.1)
private theorem phi_map (ps : List ℕ) (t : ℕ) :
    phi (ps.map tag) t = evalPhi WheelTableA10425.fast ps t := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,phi,tag,evalPhi,ih]
private def dataRows : List Row := [${ps.map(p=>"("+p+","+pi[p]+","+((p+1)*(p+1))+")").join(",")}]
private def rows (y : ℕ) := dataRows.filter (fun r => decide (r.1≤y))
private def arguments (y : ℕ) := ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse
theorem fromRows {x y c : ℕ} (rowCheck : (arguments y).map tag = rows y)
    (count : phi (rows y) x = c) : roughFor WheelTableA10425.fast x y = c := by
  change evalPhi WheelTableA10425.fast (arguments y) x = c
  rw [← phi_map,rowCheck]
  exact count
end TaggedPhi

`;
  let changed=0;
  const body=input.replace(/^(theorem rough_\d+ : roughFor WheelTableA10425.fast \d+ \d+ = \d+ :=) by decide \+kernel$/gm,
    (_,head)=>{changed++;return head+" TaggedPhi.fromRows (by decide +kernel) (by decide +kernel)";});
  if(changed!==64)throw Error("missing reflection");
  source=source.slice(0,start)+body+source.slice(end);
  const spot=source.indexOf("end CompactRank10425Wheel",source.indexOf("def roughFor (table"));
  if(spot<0)throw Error("original evaluator namespace missing");
  source=source.slice(0,spot)+helpers+source.slice(spot);
  return {source,packets:packets.length,small_ranks:3840,tagged_rows:ps.length,targets};
}
module.exports={buildTagged};
if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path"),name="OeisA247824.conjecture_2.R2.H2.R1.H1.lean";
  fs.writeFileSync(path.join(__dirname,name),buildTagged(fs.readFileSync(path.join(__dirname,"../compact",name),"utf8")).source);
}
