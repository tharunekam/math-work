import {readFileSync,writeFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {join} from "node:path";
function buildIndex(all){
 const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1},ceilPrime=n=>{while(!prime(n))n++;return n};
 const H=ceilPrime(Math.ceil(all.length/3.6)),P=ceilPrime(Math.ceil(all.length*1.21)),id=new Map(),palette=[[0,0,0]],bins=Array.from({length:H},()=>[]);
 for(const [k,r,s,t] of all){const name=[r,s,t].join(",");if(!id.has(name)){id.set(name,palette.length);palette.push([r,s,t])}bins[k%H].push([k%P,1+Math.floor(k/H)%(P-1),id.get(name)]);}
 const order=Array.from(bins.keys()).sort((a,b)=>bins[b].length-bins[a].length||a-b),slots=new Uint32Array(P),disps=new Uint32Array(H),idx=[];
 for(const i of order){if(!bins[i].length)break;let d=0;
   outer:for(;d<65536;d++){idx.length=0;for(const [base,stride,id] of bins[i]){const j=(base+stride*d)%P;if(slots[j]||idx.includes(j))continue outer;idx.push(j)}break}
   if(d===65536)throw Error("perfect hash exhausted at "+i);disps[i]=d;for(let j=0;j<idx.length;j++)slots[idx[j]]=bins[i][j][2];
 }
 let maxD=0,maxC=0;for(const x of disps)maxD=Math.max(maxD,x);for(const row of palette)for(const x of row)maxC=Math.max(maxC,x);
 const width=x=>Math.max(1,Math.ceil(Math.log2(x+1)));
 for(const [k,r,s,t] of all){const d=disps[k%H],j=(k%P+d*(1+Math.floor(k/H)%(P-1)))%P,w=palette[slots[j]];if(w[0]!==r||w[1]!==s||w[2]!==t)throw Error("compiled lookup mismatch")}
 return {H,P,dispBits:width(maxD),slotBits:width(palette.length-1),coeffBits:width(maxC),maxD,maxC,palette,disps:[...disps],slots:[...slots]};
}
function emitTwenty(old,fix,idx,clipProof) {
 const C=278460,upper=10n**20n,wm=[23,43,29,19,59,47],H=wm.reduce((a,b)=>a*BigInt(b),BigInt(C)),W=Number(upper/H)+1,bits=Math.ceil(Math.log2(W));
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function pack(xs,w){let parts=[];for(let i=0;i<xs.length;i+=32){let a=0n;for(let j=Math.min(xs.length-1,i+31);j>=i;j--)a=(a<<BigInt(w))+BigInt(xs[j]);parts.push('0x'+a.toString(16))}return '#['+parts.join(',')+']'}
 const opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 60000000 in\n';
 const B=2**idx.coeffBits, cb=BigInt(B),arr='';
 let mem='';
 for(const [name,values,w] of [['offsets',idx.disps,idx.dispBits],['owners',idx.slots,idx.slotBits],['packet',idx.palette.map(([r,s,t])=>BigInt(r)+BigInt(s)*cb+BigInt(t)*cb*cb),3*idx.coeffBits]])
   mem+=opts+'private def '+name+' : Array ℕ := '+pack(values,w)+'\n\n';
 mem+='def chosen (n : ℕ) : Witness :=\n  let k := n/278460\n  let d := unpack offsets '+idx.dispBits+' (k%'+idx.H+')\n  let j := (k%'+idx.P+'+d*(1+k/'+idx.H+'%'+(idx.P-1)+'))%'+idx.P+'\n  let id := unpack owners '+idx.slotBits+' j\n  let w := unpack packet '+3*idx.coeffBits+' id\n  ⟨w%'+B+', (w>>>'+idx.coeffBits+')%'+B+', w>>>'+2*idx.coeffBits+'⟩\n\n';
 let src=old.slice(0,old.indexOf('private def offsets :'))+mem+old.slice(old.indexOf('def ws19 :'));
 src=src.replace(/\/\-! The registered 10\^17[\s\S]*?\-\//,'/-! A first-disjunct 108-fold offset bound through 10^20. Fused masks and universal conductor complements precede 104241 indexed arithmetic witnesses. -/');
 src=src.replace(/\b10000000000000000000\b/g,'100000000000000000000').replace(/\b8952879122460\b/g,String(H)).replace(/\b1117184\b/g,String(W)).replaceAll(' 21 0 (bitmap r)',' '+bits+' 0 (bitmap r)').replace('2^(21 : ℕ)','2^('+bits+' : ℕ)').replace('change t < 2097152','change t < '+(2**bits));
 src=src.replaceAll('Range19','Range20').replaceAll('all_egyptian_through_nineteen','all_egyptian_through_twenty');
 const mm=new Map(fix.masks.map(z=>[z.m,z.mask]));
 const tail=[11,89,37,31,67,41,83,53,73,97,107,127,103,109,101,61,113,79,71],patterns=[];
 const groups=fix.groups.filter(g=>gcd(Number(H%BigInt(g.m)),g.m)===1);
 function basis(name,q,mask) {let inv=0;while(Number(H%BigInt(q))*inv%q!==1)inv++;let b=0n;for(let i=0;i<q;i++)if(mask>>((H*BigInt(i))%BigInt(q))&1n)b|=1n<<BigInt(i);
  const K=q*Math.ceil((W+q)/q),key=name+q;
  return 'def '+key+' : BasisPattern := ⟨'+q+',0x'+mask.toString(16)+','+inv+',\n  (0x'+b.toString(16)+' * ((2^'+K+'-1) / (2^'+q+'-1))) % 2^'+(W+q)+'⟩\n\n'+opts+'private theorem valid'+key+' : basisValid stride width '+key+'=true := by decide +kernel\n';
 }
 for(const q of tail)patterns.push(basis('pat',q,BigInt(mm.get(q))));
 function allTable(name,entries,tag,fn){return 'lemma '+name+' : '+entries[0]+'.all ('+fn+')=true := by\n  simp only ['+entries[0]+',List.all_cons,List.all_nil,'+entries.slice(1).map(z=>tag+z).join(',')+',Bool.true_and]\n'}
 const tabs=tail.map(q=>'pat'+q);patterns.push('def tables : List BasisPattern := ['+tabs.join(',')+']\n',allTable('tables_valid',['tables',...tabs],'valid','basisValid stride width'),clipProof);
 const clips=[];for(const g of groups){let mask=(1n<<BigInt(g.m))-1n;for(const [r] of g.rows)mask &= ~(1n<<BigInt((C*r+1)%g.m));const k='clip'+g.m;clips.push(k);patterns.push(basis('clip',g.m,mask),opts+'private theorem linked'+k+' : SierpinskiFused.groups.any (compatible '+k+')=true := by decide +kernel\n')}
 patterns.push('def clips : List BasisPattern := ['+clips.join(',')+']\n',allTable('clips_valid',['clips',...clips],'valid','basisValid stride width'),allTable('clips_linked',['clips',...clips],'linked','fun e => SierpinskiFused.groups.any (compatible e)'));
 src=src.slice(0,src.indexOf('def pat47 : BasisPattern'))+patterns.join('\n')+'\n'+src.slice(src.indexOf('end SierpinskiBitmapRange20',src.indexOf('lemma tables_valid')));
 const pairs=qs=>'['+qs.map(q=>'('+q+','+mm.get(q)+')').join(',')+']';
 src=src.replace(/def headMasks : List \(ℕ × ℕ\) := [^\n]+/,'def headMasks : List (ℕ × ℕ) := '+pairs(wm)).replace(/def tailMasks : List \(ℕ × ℕ\) := [^\n]+/,'def tailMasks : List (ℕ × ℕ) := '+pairs(tail));
 src=src.replace('intersection (tables.map (fun e => basisRowFast width e r))','intersection ((tables++clips).map (fun e => basisRowFast width e r))');
 src=src.replace('lemma verified_sound {n r : ℕ} (hn : n ≤ bound)','lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (base : n%278460=1)');
 src=src.replace('  let t := n/stride\n','  by_cases grouped : SierpinskiFused.groups.any (SierpinskiFused.groupHit (n/278460))=true\n  · simp [SierpinskiFiniteRange20.good,grouped]\n  let t := n/stride\n');
 const v1=src.indexOf('      rw [basisRowFast_eq stride width e r,row_sound he ht'),v2=src.indexOf('  have cap :',v1);
 if(v1<0||v2<v1)throw Error("bitmap proof insertion");
 src=src.slice(0,v1)+`      rcases List.mem_append.mp he with ordinary|extra
      · rw [basisRowFast_eq stride width e r,row_sound ordinary ht, ←heq]
        have hmem : (e.q,e.mask) ∈ tailMasks := by
          rw [←tables_tests]
          exact List.mem_map.mpr ⟨e,ordinary,rfl⟩
        exact List.all_eq_true.mp hp (e.q,e.mask) hmem
      · rw [basisRowFast_eq stride width e r,basisRow_sound (List.all_eq_true.mp clips_valid e extra) ht,←heq]
        exact complement_sound base (List.all_eq_true.mp clips_linked e extra) grouped
`+src.slice(v2);
 src=src.replace('lemma scan_sound (n : ℕ) (hn : n ≤ bound) (tests','lemma scan_sound (n : ℕ) (hn : n ≤ bound) (base : n%278460=1) (tests').replace('apply verified_sound hn','apply verified_sound hn base').replace('exact scan_sound n hn restMasks','exact scan_sound n hn hbase restMasks');
 src=src.replaceAll('maxHeartbeats 40000000','maxHeartbeats 160000000');
 if((src.match(/\bsorry\b|\badmit\b/g)||[]).length)throw Error("placeholder");
 return {src,W,depth:bits,stride:String(H),clips:clips.length};
}
const [root,out]=process.argv.slice(2);const manifest=JSON.parse(readFileSync(join(root,"coverage-1e20.json"),"utf8"));
const records=[];for(const f of manifest.sha256Files){const bytes=readFileSync(join(root,f.file));if(createHash("sha256").update(bytes).digest("hex")!==f.sha256)throw Error(f.file);records.push(...bytes.toString("utf8").trim().split("\n").map(JSON.parse))}
const loadGit=h=>execFileSync("git",["cat-file","blob",h],{encoding:"utf8",maxBuffer:4e6});
const old=loadGit("c0e7acef16b8fb9d3ab9ed17a4158b0d612e7028"),fix=JSON.parse(loadGit("e162822112ab0fdbd33f63186889384d7b800bb1"));
const proof=emitTwenty(old,fix,buildIndex(records),readFileSync(join(root,"clip-sound.lean.inc"),"utf8")).src;
if(createHash("sha256").update(proof).digest("hex")!=="478df06bf34208619ff941b81aa1cef4b55f43482239c2dd5fa723e2892fe89a")throw Error("unexpected generated Lean hash");
writeFileSync(out,proof);
