function renderFour(proof,emit,chunkSize=48){
  const bit=g=>1n<<BigInt(g-1),name=(p,id)=>p+String(id).padStart(5,"0"),hex=s=>BigInt("0x"+s),num=b=>b.toString(),size=b=>{let n=0;for(;b;b&=b-1n)n++;return n};
  const e=[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]],cnt=g=>g.toString(2).replace(/0/g,"").length,cover=Array.from({length:64},(_,g)=>Math.min(...Array.from({length:16},(_,s)=>e.every(([a,b],i)=>!(g&(1<<i))||(s&(1<<a|1<<b)))?cnt(s):4)));
  const m=(g,h)=>14*cover[g&h]-cnt(g)*cnt(h);
  const adj=Array.from({length:64},(_,g)=>{let s=0n;for(let h=1;h<64;h++){const a=m(g,h);if(g===h||a<=0||a*a<m(g,g)*m(h,h))s|=bit(h)}return s});
  const perFiles=[];
  for(let p=0;p<24;p++){
    const key=String(p).padStart(2,"0"),module="FourCoverFrame"+key;
    emit(module,["FourCoverPermutations"],`namespace FleetHelpers.FourCoverPermutations\nset_option maxRecDepth 100000 in\ntheorem cert${key} : consistent ${p} := by decide +kernel\nend FleetHelpers.FourCoverPermutations\n`);
    perFiles.push(module);
  }
  const nums=Array.from({length:24},(_,i)=>i);
  let dispatch=`namespace FleetHelpers.FourCoverPermutations\nopen FourCoverProgram\n\ntheorem every (p : Fin 24) : consistent p := by\n  have id : ${nums.map(i=>"p="+i).join(" ∨ ")} := by omega\n  rcases id with ${nums.map(()=>"rfl").join("|")}\n${nums.map(i=>"  · exact cert"+String(i).padStart(2,"0")).join("\n")}\n\n`;
  for(const [result,proofName,transfer] of [["Pos","reframePos","pos_image"],["Cov","reframeCov","cov_image"]]){dispatch+=`theorem ${proofName} (s t : Nat) (p : Fin 24) (done : ${result} t)\n    (inc : ∀ i : Index,s.testBit i.val=true→t.testBit (act p i).val=true) : ${result} s :=\n  ${transfer} s t (frame p) (real_invariant p (every p)) done inc\n\n`}
  emit("FourCoverFrames",perFiles,dispatch+"end FleetHelpers.FourCoverPermutations\n");
  const modules={P:[],C:[]};
  for(const [phase,rows] of [["P",proof.positive],["C",proof.coverage]]){
    const levels=new Map;
    for(let i=0;i<rows.length;i++){const k=size(hex(rows[i][0]));if(!levels.has(k))levels.set(k,[]);levels.get(k).push(i)}
    for(const k of [...levels.keys()].sort((a,b)=>a-b)){
      const list=levels.get(k);
      for(let first=0;first<list.length;first+=chunkSize){
        const module="FourCover"+phase+String(k).padStart(2,"0")+"Group"+String(Math.floor(first/chunkSize)).padStart(3,"0");
        const imports=new Set(["FourCoverFrames"]);
        let code="namespace FleetHelpers.FourCoverGround\nopen FourCoverProgram FourCoverPermutations\nset_option maxRecDepth 100000\n\n";
        const reference=(ph,id)=>{let dep=modules[ph][id];if(!dep)throw Error("Unordered antecedent "+ph+id);if(dep!==module)imports.add(dep);return name(ph,id)};
        function renamed(ph,raw,id,p){
          const obj=ph==="P"?proof.positive:proof.coverage, target=hex(obj[id][0]),ref=reference(ph,id);
          if(raw===target)return ref;
          const lemma=ph==="P"?"reframePos":"reframeCov";
          return `(${lemma} ${num(raw)} ${num(target)} ${p} ${ref} (by decide +kernel))`;
        }
        for(const id of list.slice(first,first+chunkSize)){
          const row=rows[id],s=hex(row[0]),label=name(phase,id);
          if(phase==="P"){
            const weights=row[1],children=row[2];
            if(!weights.length)code+=`theorem ${label} : Pos 0 := zero\n\n`;
            else{
              const [g,w]=weights[0],rest=weights.slice(1).map(([v,z])=>`(${v-1},${z})`).join(","),cases=weights.map(()=>"rfl").join("|");
              code+=`theorem ${label} : Pos ${num(s)} := by\n  apply positive ${num(s)} ${g-1} ${w} [${rest}] (by decide)\n  · intro p hp\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp\n    rcases hp with ${cases}\n    all_goals decide +kernel\n  · decide +kernel\n  · intro p hp\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp\n    rcases hp with ${cases}\n`;
              weights.forEach(([j],i)=>{const raw=s&~bit(j),[kid,p]=children[i];code+=`    · exact face ${num(s)} ${num(raw)} ${j-1} (by decide +kernel) ${renamed("P",raw,kid,p)}\n`});
              code+="\n";
            }
          }else if(!row[1]){code+=`theorem ${label} : Cov ${num(s)} := bounded _ ${reference("P",row[2])}\n\n`}
          else{
            const pivot=row[1],left=s&~bit(pivot),right=s&adj[pivot];
            code+=`theorem ${label} : Cov ${num(s)} :=\n  cover ${num(s)} ${num(left)} ${num(right)} ${pivot-1} (by decide +kernel) (by decide +kernel)\n    ${renamed("C",left,row[2],row[3])} ${renamed("C",right,row[4],row[5])}\n\n`;
          }
          modules[phase][id]=module;
        }
        code+="end FleetHelpers.FourCoverGround\n";
        emit(module,[...imports].sort(),code);
      }
    }
  }
  const root=proof.root;
  emit("FourCoverGround",[modules.C[root],"WeakBipartiteFourDensity"],`namespace FleetHelpers.FourCoverGround\nopen Finset CopositiveFaces FourCoverProgram WeakBipartiteFour WeakBipartiteSampling\n\ntheorem verified : nonnegative matrix univ := complete ${name("C",root)}\n\ntheorem upper {I J : Type*} [Fintype I] [Fintype J] (P : Law I) (Q : Law J)\n    (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B)\n    (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1) :\n    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤(5*Real.sqrt 7-7)/12 :=\n  WeakBipartiteFourDensity.upper verified P Q A B free a b an bn ba unit\n\nend FleetHelpers.FourCoverGround\n`);
}
const { verifyCompact } = require("./compact-replay.cjs");
const fs = require("node:fs"), path = require("node:path"), zlib = require("node:zlib"), crypto = require("node:crypto");
function main() {
  const [input, output] = process.argv.slice(2);
  if (!input || !output) throw Error("usage: node materialize.cjs compact.json.gz output-directory");
  const wire = fs.readFileSync(input), raw = wire[0] === 31 ? zlib.gunzipSync(wire) : wire;
  const proof = JSON.parse(raw.toString("utf8"));
  const verdict = verifyCompact(proof);
  const directory = path.join(output,"FleetHelpers");
  fs.mkdirSync(directory,{recursive:true});
  const modules = [];
  renderFour(proof,(name,imports,body)=>{
    const bytes = Buffer.from(imports.map(i=>"import FleetHelpers."+i).join("\n")+"\n\n"+body);
    const oid = crypto.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
    const sha256 = crypto.createHash("sha256").update(bytes).digest("hex");
    fs.writeFileSync(path.join(directory,name+".lean"),bytes);
    modules.push({name,imports,source_git_oid:oid,sha256,bytes:bytes.length});
  });
  const data = {schema:"four-cover-lean-manifest-v1", verdict, root:"FourCoverGround",
    source_bytes:modules.reduce((a,m)=>a+m.bytes,0),
    compact_gzip_sha256:crypto.createHash("sha256").update(wire).digest("hex"),
    compact_json_sha256:crypto.createHash("sha256").update(raw).digest("hex"), modules};
  fs.writeFileSync(path.join(output,"manifest.json"),JSON.stringify(data,null,2)+"\n");
  console.log(JSON.stringify({modules:modules.length,bytes:data.source_bytes,root:data.root}));
}
if(require.main===module)main();
