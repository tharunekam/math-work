import {readFile,writeFile,mkdir} from "node:fs/promises";
import {join} from "node:path";

async function nineBanks(bdd,report,delay,limit){
 const N=bdd.nodes.length+2,K=bdd.width,bit=new Uint8Array(N),lo=new Uint16Array(N),hi=new Uint16Array(N);
 for(let i=2;i<N;i++){[bit[i],lo[i],hi[i]]=bdd.nodes[i-2];}
 function advance(n,k,v){return n>=2&&bit[n]===k?(v?hi[n]:lo[n]):n}
 function reset(x,d){let a=x>>>0,b=Math.floor(x/4294967296);while(d--){const v=(((a<<1)|1)^(a|(a>>>1)|(b<<31)))>>>0;b=(((b<<1)|(a>>>31))^(b|(b>>>1)))>>>0;a=v}return((a>>>2)|(b<<30))>>>0}
 const mods=[],rows=[],stats=[];for(let t=1;t<=9;t++){const lines=["import W51NineMasks","","namespace W51.NineMaskFamilies","open W51.WeightedPrefix W51.CrossPrefix","","private abbrev D := W51.NineMasks.monitor.diagram","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""];for(const f of report.families.filter(q=>q.t===t&&q.nodes)){const end=K+f.d+2,d=f.d,id=f.proof;let pieces=0,joins=0;function build(k,x,a,b){const n={k,x,a,b,leaves:1};if(a===1||b===0)return n;if(k>=end)throw Error("Unclosed mask implication");function child(flag){const xx=x+flag*2**k,j=k-d-2;return build(k+1,xx,advance(a,k,flag),j<0?b:advance(b,j,(reset(xx,d)>>>j)&1))}const l=child(0),r=child(1);n.leaves=l.leaves+r.leaves;if(n.leaves>limit)n.children=[l,r];return n}
 let a=f.old;for(let j=0;j<7;j++)a=advance(a,j,(f.p>>>j)&1);const root=build(7,f.p,a,f.next);if(root.leaves!==f.leaves)throw Error("Independent cover mismatch");function emit(n){const fuel=end-n.k,sig="tree D "+[d,fuel,n.k,n.x,n.a,n.b].join(" ")+"=true";if(!n.children){const z="leaf"+id+"_"+pieces++;lines.push("private theorem "+z+" : "+sig+" := by decide +kernel");return z}const l=emit(n.children[0]),r=emit(n.children[1]),z="join"+id+"_"+joins++;lines.push("private theorem "+z+" : "+sig+" :=","  merge D (d := "+d+") (f := "+(fuel-1)+") (k := "+n.k+") (p := "+n.x+") (old := "+n.a+") (next := "+n.b+") "+l+" "+r);return z}
 const top=emit(root);lines.push("theorem mask"+id+" : block D "+[f.old,f.next,f.p].join(" ")+"=true := "+top,"","#print axioms mask"+id,"");stats.push({proof:id,stage:t,budget:f.budget,pattern:f.p,leaves:f.leaves,pieces,joins});}lines.push("end W51.NineMaskFamilies","");mods.push({name:"W51NineMaskStage"+t,source:lines.join("\n")});await new Promise(r=>setTimeout(r,0));}
 const ls=mods.map(r=>"import "+r.name);ls.push("","namespace W51.NineMaskComplete","open W51.BlackPairDelay W51.ResetDeficit W51.CrossPrefix W51.NineMasks","","set_option maxRecDepth 100000","set_option maxHeartbeats 0","");
 for(let b=0;b<3;b++){const ps=Array.from({length:128},(_,p)=>p).filter(p=>b+delay[p]>=9);ls.push("private theorem classify"+b+" : ∀ p : Fin 128, 9≤"+b+"+delay p.val →","    "+ps.map(p=>"p.val="+p).join(" ∨ ")+" := by decide +kernel","");}
 for(let t=0;t<9;t++)for(let b=0;b<3;b++){const fs=report.families.filter(q=>q.t===t+1&&q.budget===b);ls.push("private theorem stage"+t+"_"+b+" (p : Fin 128) (useful : 9≤"+b+"+delay p.val) :","    block monitor.diagram (monitor.root "+(t+1)+" "+b+") (monitor.root "+t+" ("+b+"+delay p.val-9)) p.val=true := by","  have classified := classify"+b+" p useful","  rcases classified with "+fs.map(()=>"h").join(" | "),...fs.map(q=>"  · exact h.symm ▸ W51.NineMaskFamilies.mask"+q.proof),"");}
 ls.push("theorem checked : Checked monitor := by","  intro t b p ht hb hp critical","  have times : "+Array.from({length:9},(_,t)=>"t="+t).join(" ∨ ")+" := by omega","  have budgets : b=0 ∨ b=1 ∨ b=2 := by omega","  rcases times with "+Array(9).fill("h").join(" | ")+" <;> subst t <;> rcases budgets with h|h|h <;> subst b");
 for(let t=0;t<9;t++)for(let b=0;b<3;b++)ls.push("  · exact stage"+t+"_"+b+" ⟨p,hp⟩ critical");
 ls.push("","theorem exact_costs : W51.ResetExtremalCost.maximum 9=78 ∧ W51.ResetExtremalCost.maximum 10=87 :=","  W51.ResetDeficit.nine_ten monitor checked","","#print axioms checked","#print axioms exact_costs","end W51.NineMaskComplete","");mods.push({name:"W51NineMaskComplete",source:ls.join("\n")});return{mods,stats};
}

const [leanPath,delayPath,reportPath,out]=process.argv.slice(2);
if(!leanPath||!delayPath||!reportPath||!out)throw Error("Supply W51NineMasks.lean, W51BlackPairDelay.lean, nine-mask-certificate.json, and an output directory.");
const [lean,raw,json]=await Promise.all([readFile(leanPath,"utf8"),readFile(delayPath,"utf8"),readFile(reportPath,"utf8")]);
const meta=JSON.parse(json),packed=BigInt(lean.match(/private def data : Nat := (0x[0-9a-f]+)/)[1]),width=Math.ceil(Math.log2(meta.records+2)),size=2**width,span=5+2*width;
const nodes=Array.from({length:meta.records},(_,j)=>{const z=packed>>BigInt(j*span);return [Number(z%32n),Number(z/32n%BigInt(size)),Number(z/BigInt(32*size)%BigInt(size))]});
if(packed>>BigInt(span*nodes.length))throw Error("Trailing decision diagram record");
const t=BigInt(raw.match(/private def table : Nat := (\d+)/)[1]),delay=Array.from({length:128},(_,i)=>Number(t>>BigInt(4*i)&15n));
const result=await nineBanks({nodes,width:meta.width},{families:meta.families},delay,1024);
if(result.mods.length!==10||result.stats.length!==365)throw Error("Mask proof structure changed");
await mkdir(out,{recursive:true});for(const m of result.mods)await writeFile(join(out,m.name+".lean"),m.source);
console.log(JSON.stringify(result.stats,null,2));
