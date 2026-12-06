"use strict";
function buildSegments(all,count,size=524286) {
  const Y=24301,primeCut=count(Y-1),points=new Map();
  const queries=[];
  for(const [k,rows] of Object.entries(all))for(const row of rows){
    const end=Math.floor(row.argument/2),val=row.rank-primeCut+1;
    if(points.has(end)&&points.get(end)!==val)throw Error("Conflicting odd-prefix ranks");
    points.set(end,val);queries.push({k:Number(k),iteration:row.iteration,argument:row.argument,end,rank:row.rank,val});
  }
  const max=Math.max(...points.keys()),segments=[],endings=[];
  let A=0,c=0;
  while(A<max){
    const S=Math.min(size,max-A),end=A+S;
    const cut=A===0?Y:[2048,4096,8192,12288,16384,20480,Y].find(k=>2*end<k*k);
    if(cut===undefined||!(cut===Y||(cut<=Y&&Y<=2*A+1&&2*end<cut*cut)))throw Error("Invalid adjusted sieve cutoff");
    const fc=count(2*end-1)-primeCut+1;
    if(points.has(end)&&points.get(end)!==fc)throw Error("Boundary rank mismatch");
    const entries=[...points].filter(([p])=>A<p&&p<=end).sort((a,b)=>a[0]-b[0]).map(([p,v])=>[p-A,v]);
    if(!entries.length||entries.at(-1)[0]!==S)entries.push([S,fc]);
    if(entries.at(-1)[1]!==fc||entries[0][1]<c)throw Error("Invalid local ranks");
    const index=segments.length;segments.push({index,A,S,cut,start:c,rows:entries,stop:fc});
    endings.push(end);A=end;c=fc;
  }
  for(const q of queries){const s=segments.find(x=>x.A<q.end&&q.end<=x.A+x.S);q.block=s.index;q.offset=q.end-s.A;}
  return {Y,primeCut,size,segments,queries};
}
function render(table) {
  const {Y,primeCut,segments,queries}=table, pair=([t,v])=>"("+t+","+v+")";
  const header=["import SegmentRanks","","/-! Exact strict-prime ranks for the registered forward iterations. -/","","namespace ForwardRanks854.Table","open ForwardRanks854 H2SegT H2WheelF","set_option maxRecDepth 250000",""].join("\n");
  const lines=[header,`abbrev F := Fc ${Y}
abbrev Good (A : ℕ) (rows : List (ℕ × ℕ)) := ∀ p ∈ rows, F (A+p.1) = p.2
theorem certifyBlock (A S k c : ℕ) (rows : List (ℕ × ℕ))
    (bounds : 3 ≤ k ∧ k ≤ 31111 ∧ S ≤ 524286 ∧
      (k = ${Y} ∨ k ≤ ${Y} ∧ ${Y} ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : verify (segTab A S (filt k H2FL.FL)) S 0 c rows = true) : Good A rows :=
  verify_correct (k := k) (o := 0) (c := c)
    (H2FL.okF (k := k) (by omega) bounds.2.1) bounds.1 bounds.2.2.2
    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok

theorem primeCut : Nat.primeCounting ${Y-1} = ${primeCut} :=
  (H2TargetRank.primeCount_list (H2FL.okF (k := ${Y}) (by decide) (by decide))).trans (by decide +kernel)
theorem read {n i c : ℕ} (h : F i = c) (bounds : ${Y} ≤ n ∧ n-1 < ${Y}^2 ∧ n/2 = i) :
    Nat.primeCounting' n = c+${primeCut}-1 :=
  prime_equation (by omega) (by decide) bounds.2.1 bounds.1 (bounds.2.2.symm ▸ h) primeCut

theorem initial : F 0 = 0 := by simp [F, Fc]`];
  for(const b of segments){
    const {index:i,A,S,cut:k,start:c,rows,stop}=b;
    lines.push("def r"+i+" : List (ℕ × ℕ) := ["+rows.map(pair).join(",")+"]\n"+
      "theorem b"+i+" : Good "+A+" r"+i+" := certifyBlock "+A+" "+S+" "+k+" "+c+" r"+i+" (by decide) "+(i?"e"+(i-1):"initial")+" (by decide +kernel)\n"+
      "theorem e"+i+" : F "+(A+S)+" = "+stop+" := b"+i+" ("+S+","+stop+") (by decide)");
  }
  for(const q of queries){const {k,iteration:i,argument:n,rank,val,block,offset}=q;
    lines.push("theorem q"+k+"_"+i+" : Nat.primeCounting' "+n+" = "+rank+" :=\n  read (n := "+n+") (b"+block+" ("+offset+","+val+") (by decide)) (by decide)");
  }
  const whole=lines.join("\n\n")+"\n\n"+["q16_183","q17_169","q18_234","q19_231"].map(x=>"#print axioms "+x).join("\n")+"\nend ForwardRanks854.Table\n";
  function calibration(which){const lines=[header];for(const i of which){const b=segments[i];lines.push("theorem calibration"+i+" : verify (segTab "+b.A+" "+b.S+" (filt "+b.cut+" H2FL.FL)) "+b.S+" 0 "+b.start+" ["+b.rows.map(pair).join(",")+"] = true := by decide +kernel","#print axioms calibration"+i);}return lines.join("\n\n")+"\nend ForwardRanks854.Table\n";}
  return {whole,calibration};
}
module.exports={buildSegments,render};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const table=JSON.parse(fs.readFileSync(path.join(__dirname,"intervals.json"),"utf8"));
  const out=process.argv[2]||__dirname;fs.mkdirSync(out,{recursive:true});
  const {whole,calibration}=render(table);
  fs.writeFileSync(path.join(out,"RankTable.lean"),whole);
  for(const i of [0,100,282,562])fs.writeFileSync(path.join(out,"Calibration"+i+".lean"),calibration([i]));
}
