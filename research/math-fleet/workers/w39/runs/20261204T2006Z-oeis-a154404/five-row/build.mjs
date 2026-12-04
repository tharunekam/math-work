import {createHash} from "node:crypto";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";

function fiveData(cert) {
    function crt(parity, entries) {
        let M = 2n, R = BigInt(parity);
        for (const [rawMod, rawResidue] of entries) {
            const q=BigInt(rawMod), r=BigInt(rawResidue);
            let a=M, b=q, u=1n, v=0n;
            while (b!==0n) { const k=a/b; [a,b]=[b,a%b]; [u,v]=[v,u-k*v]; }
            if (q<=1n || a!==1n || r<0n || r>=q) throw new Error("Invalid CRT input");
            R += M*(((r-R)*u%q+q)%q);
            M *= q;
        }
        return [M,R];
    }
    function fib(n,q) {
        let a=0n,b=1n;
        for(const digit of n.toString(2)) {
            const c=((a*(2n*b-a))%q+q)%q, e=(a*a+b*b)%q;
            [a,b]=digit==="0"?[c,e]:[e,(c+e)%q];
        }
        return [a,b];
    }
    const P=cert.base.period, shifts=cert.base.shifts;
    if(P!==10080 || cert.base.parity!==1 || shifts.join(",")!=="1,2,5,14,42") throw new Error("Unexpected wheel");
    const extras=cert.groups.flatMap(g=>g.moduli.map(m=>[m.modulus,m.residue]));
    const [B,R0]=crt(cert.base.parity,cert.base.residues);
    const [M,R]=crt(cert.base.parity,[...cert.base.residues,...extras]);
    const baseDivisors=cert.base.residues.map(([p])=>BigInt(p));
    const unresolved=new Map();
    let a=0n, b=1n;
    for(let j=0;j<P;j++){
        for(const d of shifts){
            const u=(R0+B-(a+BigInt(d))%B)%B;
            const divisible=u%2n===0n || baseDivisors.some(q=>u%q===0n);
            if(u===0n || (u>2n && B%u===0n) || !divisible) unresolved.set(j+","+d,a);
        }
        [a,b]=[b,(a+b)%B];
    }
    if(a!==0n || b!==1n) throw new Error("The base orbit does not close");
    const holes=[], factors=[];
    for (const group of cert.groups) {
        const k=group.k, T=P*k;
        const available=group.moduli.map(m=>{
            const q=BigInt(m.modulus);
            const [f,next]=fib(T,q);
            if(q<=1n || M%q!==0n || f!==0n || next!==1n) throw new Error("Invalid lifted period");
            const fact={q:q.toString(),k,index:factors.length};
            factors.push(fact);
            return fact;
        });
        for (const [j,d] of group.closed) {
            const key=j+","+d, baseValue=unresolved.get(key);
            if(baseValue===undefined) throw new Error("Duplicate or unknown hole");
            const witnesses=[];
            for(let h=0;h<k;h++){
                const fact=available.find(({q:raw})=>{
                    const q=BigInt(raw);
                    return (fib(j+P*h,q)[0]+BigInt(d))%q===R%q && (q+baseValue+BigInt(d))%B!==R0;
                });
                if(!fact) throw new Error("No checked factor for "+[j,d,h]);
                witnesses.push(fact.index);
            }
            holes.push({j,d,k,witnesses});
            unresolved.delete(key);
        }
    }
    if(unresolved.size || holes.length!==91 || factors.length!==60 ||
       holes.reduce((a,h)=>a+h.witnesses.length,0)!==261) throw new Error("Incomplete hole coverage");
    return {M:M.toString(),R:R.toString(),B:B.toString(),R0:R0.toString(),P,holes,factors};
}

function fiveModules(data) {
    const {M,R,B,R0,P,holes,factors}=data, ns="W39FiveRows";
    const files={}, phase={support:[],base1:[],base2:[],factors:[],lifts1:[],lifts2:[],assemble:[]};
    const names=["PartialRowCover.Segment.append","PartialRowCover.covered_or_hole","PartialRowCover.no_sum_of_rowOK",
        "LiftedRowCover.fiber_period","LiftedRowCover.reject_point","LiftedRowCover.reject_hole"];
    function add(name, stage, imports, body) {
        files[name]=[...new Set(imports)].map(n=>"import "+n).join("\n")+
            `\n\nnamespace ${ns}\n\nset_option maxRecDepth 32768\nset_option maxHeartbeats 8000000\n\n${body}\nend ${ns}\n`;
        phase[stage].push(name);
        for(const m of body.matchAll(/^theorem (\w+)/gm)) names.push(ns+"."+m[1]);
    }
    function together(labels, join) {
        if(labels.length===1)return labels[0];
        const mid=Math.floor(labels.length/2);
        return join(together(labels.slice(0,mid),join),together(labels.slice(mid),join));
    }
    const appendTerm=(a,b)=>`(PartialRowCover.Segment.append ${a} ${b})`;
    const batches=Array.from({length:13},(_,i)=>holes.map((h,index)=>({...h,index})).slice(7*i,7*i+7));
    const lists=batches.map((_,i)=>"holeList"+i);
    const dataMod=ns+"Data";
    let common=`abbrev M : ℕ := ${M}\nabbrev R : ℕ := ${R}\nabbrev B : ℕ := ${B}\nabbrev R₀ : ℕ := ${R0}\n\n`;
    for(const [i,batch] of batches.entries()){
        common+=`def ${lists[i]} : List (ℕ × ℕ) := [${batch.map(h=>`(${h.j}, ${h.d})`).join(", ")}]\n`;
    }
    common+=`\ndef holes : List (ℕ × ℕ) := ${together(lists,(a,b)=>`(${a} ++ ${b})`)}\n\n`;
    common+=`theorem coarse : LiftedRowCover.Coarse M R B R₀ 10080 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

def Closed (cell : ℕ × ℕ) : Prop :=
  ∀ {n p s : ℕ}, n % M = R → Nat.Prime p → s % 10080 = cell.1 → n ≠ p + Nat.fib s + cell.2

theorem closed_empty : ∀ y ∈ ([] : List (ℕ × ℕ)), Closed y := by simp

theorem closed_cons {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} (head : Closed x)
    (tail : ∀ y ∈ xs, Closed y) : ∀ y ∈ x :: xs, Closed y := by
  intro y hy
  rcases List.mem_cons.mp hy with he | he
  · rcases he with rfl
    exact head
  · exact tail y he

theorem closed_append {xs ys : List (ℕ × ℕ)}
    (left : ∀ y ∈ xs, Closed y) (right : ∀ y ∈ ys, Closed y) : ∀ y ∈ xs ++ ys, Closed y := by
  intro y hy
  rcases List.mem_append.mp hy with he | he
  · exact left y he
  · exact right y he

`;
    add(dataMod,"support",["PartialRowCover","WitnessLower"],common);
    for(let g=0;g<8;g++) {
        let body="";const chunks=[];
        for(let i=g*10;i<(g+1)*10;i++) {
            const name="baseChunk"+i;chunks.push(name);
            body+=`theorem ${name} : PartialRowCover.Segment B R₀ holes ${126*i} 126 := by decide\n\n`;
        }
        body+=`theorem baseBatch${g} : PartialRowCover.Segment B R₀ holes ${1260*g} 1260 :=\n  ${together(chunks,appendTerm)}\n`;
        add(ns+"Base"+g,g<4?"base1":"base2",[dataMod],body);
    }
    for(let g=0;g<6;g++){
        let body="";
        for(const f of factors.slice(10*g,10*g+10)){
            body+=`abbrev divisor${f.index} : ℕ := ${f.q}\ntheorem factor${f.index} : LiftedRowCover.Factor M divisor${f.index} (10080 * ${f.k}) := by\n  refine ⟨by decide, by decide, ?_⟩\n  unfold LiftedRowCover.Returns\n  decide\n\n`;
        }
        add(ns+"Factors"+g,"factors",[dataMod],body);
    }
    for(const [g,batch] of batches.entries()){
        const imports=[dataMod];let body="";
        for(const {j,d,k,index,witnesses} of batch){
            for(const [h,idx] of witnesses.entries()){
                imports.push(ns+"Factors"+Math.floor(idx/10));
                body+=`theorem point${index}_${h} : LiftedRowCover.Point M R B R₀ 10080 ${k} ${j} ${d} ${h} divisor${idx} :=\n  ⟨factor${idx}, by decide, by decide⟩\n\n`;
            }
            body+=`theorem hole${index} : Closed (${j}, ${d}) := by
  intro n p s hn hp hs
  change s % 10080 = ${j} at hs
  change n ≠ p + Nat.fib s + ${d}
  have points : ∀ h < ${k}, ∃ q, LiftedRowCover.Point M R B R₀ 10080 ${k} ${j} ${d} h q := by
    intro h hh
    have hcases : ${witnesses.map((_,h)=>"h = "+h).join(" ∨ ")} := by omega
    rcases hcases with ${witnesses.map(()=>"rfl").join(" | ")}
`;
            body+=witnesses.map((idx,h)=>`    · exact ⟨divisor${idx}, point${index}_${h}⟩`).join("\n");
            body+=`\n  exact LiftedRowCover.reject_hole coarse (by decide : 0 < ${k}) points hn hp hs\n\n`;
        }
        const spine=batch.reduceRight((s,h)=>`(closed_cons hole${h.index} ${s})`,"closed_empty");
        body+=`theorem closedBatch${g} : ∀ y ∈ ${lists[g]}, Closed y :=\n  ${spine}\n`;
        add(ns+"Lifts"+g,g<7?"lifts1":"lifts2",imports,body);
    }
    const baseBatches=Array.from({length:8},(_,i)=>"baseBatch"+i);
    let final=`theorem baseChecked : PartialRowCover.Segment B R₀ holes 0 10080 :=\n  ${together(baseBatches,appendTerm)}\n\n`;
    final+=`theorem allClosed : ∀ y ∈ holes, Closed y :=\n  ${together(lists.map((_,i)=>"closedBatch"+i),(a,b)=>`(closed_append ${a} ${b})`)}\n\n`;
    final+=`theorem no_first_five_rows {n p s t : ℕ} (hn : n % M = R) (hp : Nat.Prime p)
    (ho : Odd p) (lo : 1 ≤ t) (hi : t ≤ 5) : n ≠ p + Nat.fib s + catalan t := by
  have h2 : 2 < p := by
    have hmin := hp.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  have hnB : n % B = R₀ := calc
    n % B = (n % M) % B := (Nat.mod_mod_of_dvd n coarse.divides).symm
    _ = R % B := by rw [hn]
    _ = R₀ := coarse.residue
  have forbid (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 14 ∨ d = 42) :
      n ≠ p + Nat.fib s + d := by
    rcases PartialRowCover.covered_or_hole coarse.cycle (by decide) baseChecked s d hd with hit | hole
    · exact PartialRowCover.no_sum_of_rowOK (by decide) hnB hp h2 hit
    · exact allClosed (s % 10080, d) hole hn hp rfl
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl
`;
    const shifts=[1,2,5,14,42];
    for(const [i,d] of shifts.entries()){
        let incl=i===4?"rfl":"Or.inl rfl";for(let z=0;z<i;z++)incl=`Or.inr (${incl})`;
        final+=`  · have hc : catalan ${i+1} = ${d} := by rw [← HouZengCertificate.catalanValue_eq]; decide\n    rw [hc]\n    exact forbid ${d} (${incl})\n`;
    }
    final+=`
theorem registered_witness_index {n p s t : ℕ} (hn : n % M = R)
    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 6 ≤ t := by
  obtain ⟨hp, ho, _, _, ht, _, hsum⟩ := hw
  change 1 ≤ t at ht
  change p + Nat.fib s + catalan t = n at hsum
  by_contra! h
  have hi : t ≤ 5 := by omega
  exact (no_first_five_rows hn hp ho ht hi) hsum.symm
`;
    const finalMod=ns+"Final",audit=ns+"Audit";
    add(finalMod,"assemble",baseBatches.map((_,i)=>ns+"Base"+i).concat(lists.map((_,i)=>ns+"Lifts"+i)),final);
    files[audit]=`import ${finalMod}\n\nexample {n p s t : ℕ} (hn : n % ${M} = ${R})\n    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 6 ≤ t :=\n  ${ns}.registered_witness_index hn hw\n\n`+names.map(n=>"#print axioms "+n).join("\n")+"\n";
    phase.assemble.push(audit);
    return {files,phase,names,audit};
}

const [certificate, directory] = process.argv.slice(2);
if (!certificate || !directory) throw new Error("Usage: node build.mjs POSITIVE.json OUTPUT");
const bytes = readFileSync(certificate);
const blob = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
if (blob !== "ac3463951466c1d54d126f43e55c176d021fe7bd") throw new Error("Input certificate SHA mismatch");
const data = fiveData(JSON.parse(bytes.toString("utf8")));
const plan = fiveModules(data);
const out = resolve(directory);
mkdirSync(out, {recursive:true});
for (const [name,source] of Object.entries(plan.files)) writeFileSync(join(out, name + ".lean"),source);
const manifest = {certificate_git_blob:blob, modulus:data.M, residue:data.R, base_modulus:data.B,
    base_residue:data.R0, base_period:data.P, factor_count:data.factors.length,
    hole_count:data.holes.length, point_count:data.holes.reduce((n,h)=>n+h.witnesses.length,0),
    phases:plan.phase, names:plan.names, audit:plan.audit};
writeFileSync(join(out,"manifest.json"),JSON.stringify(manifest,null,2)+"\n");
