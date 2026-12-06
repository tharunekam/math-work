"use strict";
function renderBounded(base, part, ftabs){
 const one=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing "+a);return s.slice(i,j)};
 const packetEnd='end MathFleet.W114.Branch47Data';
 const start=base.indexOf(packetEnd);
 if(start<0)throw Error("Full numerical price reader absent");
 const prefix=base.slice(0,start+packetEnd.length);
 const tags=new Map(ftabs.selected);
 const parts=part.cuts, f=part.factors;
 const ids=new Map(f.map((v,i)=>[v,i]));
 const oldTrunk=one(base,'private def readNat (s : ℕ)','private structure Z where');
 let head=oldTrunk.replace('private def decode (i : ℕ) : Spec :=\n  let s := (encoded[i]?).getD 0','private def decode (s : ℕ) : Spec :=')
 .replace('  let (b,j) := readNat j\n','').replace('  let (db,j) := readNat j\n','')
 .replace('mkPos b o t nx,mkPos (b+db) (o+doff) (t+dt) dn','mkPos 0 o t nx,mkPos 0 (o+doff) (t+dt) dn');
 if(head.includes('encoded[')||head.includes('mkPos b ')||head.includes('(db,j)'))throw Error("Stale original cursor dependence");
 const helpers=`private def state (p : Spec) : MathFleet.W114.ZeroThree.State :=
  (p.root.level,p.root.lower,p.root.scale,p.root.factors)

private def C (code : ℕ) (cuts : List ZeroCut)
    (ok : (runZero (state (decode code)) cuts packet (decode code).prior (decode code).before).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : ZeroCut :=
  ⟨⟨state (decode code), verifyZeroChunk _ cuts packet (decode code).prior (decode code).before ok⟩, (decode code).after⟩

private abbrev runM (p : Spec) (zs : List ZeroCut) (ps : List PositiveCut) : Bool × Position :=
  runMixed zs ps packet p.root.level p.root.lower p.root.threes p.root.scale p.root.factors p.prior p.before

private def M (code : ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : (runM (decode code) zs ps).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : PositiveCut :=
  ⟨(decode code).root, verifyMixedChunk _ zs ps packet (decode code).prior (decode code).before ok, (decode code).after⟩
`;
 function payload(list){
  let value=0n,power=1n;
  for(const v of list){let n=BigInt(v);if(n<0n)throw Error("Unsigned field");do{const lo=n%128n;n/=128n;value+=power*(lo+(n?128n:0n));power*=256n}while(n)}
  return value.toString(16);
 }
 const offset=p=>p[3]<0?0:p[3]-p[2]+1;
 const refs=a=>'['+a.map(j=>'a'+j).join(',')+']';
 const lines=parts.map((s,i)=>{
  const pow=BigInt(s.D).toString(2).length-1,lo=s.before,hi=s.after;
  if(s.deps.some(j=>j>=i)||s.xs.some(f=>!ids.has(f))||1n<<BigInt(pow) !==BigInt(s.D))throw Error("Invalid arithmetical state");
  const prior=tags.get(lo[2])===2?s.prior:0;
  const values=[s.level,s.c,pow,s.xs.length,...s.xs.map(k=>ids.get(k)),prior,lo[1],lo[2],offset(lo),hi[1]-lo[1],hi[2]-lo[2],offset(hi)];
  let zs=s.deps.filter(j=>!parts[j].c),ps=s.deps.filter(j=>parts[j].c);
  if(!s.c&&ps.length)throw Error("Positive child under zero");
  return 'private def a'+i+' := '+(s.c?'M':'C')+' 0x'+payload(values)+' '+refs(zs)+(s.c?' '+refs(ps):'');
 });
 const last=parts.length-1, final=base.slice(base.indexOf('theorem closed_45_47_1_268435456_13_19_31_43_47 :')).replace('(checked478).proof','a'+last+'.proof');
 if(!final.includes('theorem OMA.solution')||!final.includes('have h := a'+last+'.proof'))throw Error("Missing unconditional bridge");
 return prefix+'\n\nnamespace MathFleet.W114.Branch47Upper\nopen MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree\n\nprivate abbrev packet := MathFleet.W114.Branch47Data.packet\nprivate def factors : Array ℕ := #['+f.join(',')+']\n\n'+head+helpers+'\n'+lines.join('\n')+'\n\n'+final;
}
module.exports={renderBounded};
