import fs from 'node:fs';
import path from 'node:path';
function nineCutBank(){
const all=Array.from({length:9},(_,i)=>i), vertices=s=>all.filter(i=>s&(1<<i)),cands=Array.from({length:512},(_,s)=>vertices(s)).filter(s=>s.length===5),words=[],freq={},recipes=new Map;
function make(q){const g=all.map(()=>Array(9).fill(false)),add=(i,j)=>g[i][j]=g[j][i]=true;add(0,1);add(0,2);add(1,2+Number(q>=4096));for(let i=0;i<4;i++)for(let j=0;j<3;j++)if(q&(1<<(3*i+j)))add(i+2,j+6);
function store(kind,seed){const pi=[...seed,...all.filter(i=>!seed.includes(i))];if(pi.length!==9||new Set(pi).size!==9)throw Error('Bad permutation');let w=kind*(2**36);for(let j=0;j<9;j++)w+=pi[j]*16**j;freq[kind]=(freq[kind]??0)+1;recipes.set(w,[kind,pi]);return w;}
for(const i of all){const dst=all.filter(j=>g[i][j]);if(dst.length>=3)return store(0,[i,...dst.slice(0,3)]);}
for(const v of cands)if(v.every(i=>v.every(j=>!g[i][j])))return store(1,v);
const cc=[];for(const i of all){if(cc.some(c=>c.includes(i)))continue;const c=[i];let v=i;while(true){const u=all.find(j=>g[v][j]&&!c.includes(j));if(u===undefined)break;c.push(u);v=u;}cc.push(c);}
if(cc.length===1 && g[cc[0][0]][cc[0][8]])return store(5,cc[0]);
for(const v of cc){if(v.length<3||!(v.length%2)||!g[v[0]][v.at(-1)])continue;for(const i of all)for(const j of all)if(i<j&&!v.includes(i)&&!v.includes(j)&&g[i][j])return store((v.length+1)/2,[i,j,...v]);}
throw Error('no witness at '+q);}
for(let q=0;q<8192;q++)words.push(make(q));return {words,recipes:[...recipes],freq};
}
function checkCut(B){const ws=B.recipes.map(s=>s[0]),counts=[0,0,0,0,0,0];for(let q=0;q<8192;q++){const w=BigInt(B.words[q]),n=Number(w>>36n),f=i=>Number((w>>BigInt(i*4))&15n)%9,edge=(a,b)=>{let i=Math.min(f(a),f(b)),j=Math.max(f(a),f(b));if(i===0)return j===1||j===2;if(i===1)return j===((q & 4096)?3:2);if(i<6&&j>=6)return Boolean(q & (1 << ((i-2)*3+j-6)));return false;};if(new Set(Array.from({length:9},(_,i)=>f(i))).size!==9)throw Error('nonpermutation');let ok;if(n===0)ok=[1,2,3].every(j=>edge(0,j));else if(n===1)ok=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>j===i||!edge(i,j)).every(Boolean)).every(Boolean);else {const len=n===5?9:2*n-1,offset=n===5?0:2;ok=(n===5||edge(0,1))&&Array.from({length:len},(_,i)=>edge(offset+i,offset+(i+1)%len)).every(Boolean);}if(!ok)throw Error('bad verdict at '+q);counts[n]++;}return {inputs:8192,distinct_recipes:ws.length,degree_three:counts[0],independent_five:counts[1],triangle_plus_edge:counts[2],pentagon_plus_edge:counts[3],heptagon_plus_edge:counts[4],hamiltonian:counts[5]};}
function emitNineCut(B,core){const ns='Erdos132.NineCut',ws=B.recipes.map(a=>a[0]),idx=new Map(ws.map((w,i)=>[w,i])),R=B.words.map(x=>idx.get(x)),pk=[];for(let j=0;j<R.length;j+=64){let x=0n;for(let i=63;i>=0;i--)x=(x<<7n)+BigInt(R[i+j]);pk.push(x.toString());}
const data=`import NineCutCore\n\nnamespace ${ns}\n\nprivate def columns : List Nat := [\n  ${pk.join(',\n  ')}]\n\nprivate def bank : List Nat := [\n  ${ws.join(',\n  ')}]\n\ndef recipe (i : Fin ${ws.length}) : Nat := bank.getD i.val 0\n\ndef recipeIndex (q : Nat) : Fin ${ws.length} :=\n  ⟨(((columns.getD (q / 64) 0) >>> (7*(q%64))) &&& 127) % ${ws.length}, Nat.mod_lt _ (by decide)⟩\n\ndef witness (q : Nat) : Nat := recipe (recipeIndex q)\n\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\ntheorem every_permutation : ∀ j : Fin ${ws.length}, permutation (recipe j) = true := by\n  decide +kernel\n\nend ${ns}\n#print axioms ${ns}.every_permutation\n`;
const out={'NineCutCore.lean':core,'NineCutData.lean':data},mods=[];
for(let block=0;block<8;block++){const name='NineCutPage'+String(block).padStart(2,'0');mods.push(name);let s=`import NineCutData\n\nnamespace ${ns}\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n\n`;for(let i=16*block;i<16*(block+1);i++){s+=`theorem p${i} : ∀ j : Fin 64, fits (64*${i}+j.val) (witness (64*${i}+j.val)) = true := by\n  decide +kernel\n\n`;}s+=`end ${ns}\n#print axioms ${ns}.p${16*block+15}\n`;out[name+'.lean']=s;}
let all=mods.map(m=>'import '+m).join('\n')+`\n\nnamespace ${ns}\nset_option maxRecDepth 8192\n\nprivate theorem complete_pages (b : Fin 128) :\n    ∀ j : Fin 64, fits (64*b.val+j.val) (witness (64*b.val+j.val)) = true := by\n  rcases b with ⟨b,h⟩\n  match b with\n`;for(let i=0;i<128;i++)all+=`  | ${i} => exact p${i}\n`;all+=`  | a+128 => omega\n\ntheorem exhaustive (q : Fin 8192) : fits q.val (witness q.val) = true := by\n  let b : Fin 128 := ⟨q.val/64, by omega⟩\n  let j : Fin 64 := ⟨q.val%64, by omega⟩\n  have e : 64*b.val+j.val=q.val := by dsimp [b,j]; omega\n  simpa only [e] using complete_pages b j\n\ntheorem chart_injective (q : Nat) : ∀ i j : Fin 9, vertex (witness q) i.val = vertex (witness q) j.val → i = j := by\n  have h := every_permutation (recipeIndex q)\n  exact of_decide_eq_true h\n\nend ${ns}\n#print axioms ${ns}.exhaustive\n#print axioms ${ns}.chart_injective\n`;out['NineCutExhaustive.lean']=all;return out;}
const out = process.argv[2];
if (!out) throw new Error("Usage: node generate.mjs output-directory");
const bank=nineCutBank(); const check=checkCut(bank);
const core=fs.readFileSync(new URL("NineCutCore.lean",import.meta.url),"utf8");
fs.mkdirSync(out,{recursive:true});
for(const [name,source] of Object.entries(emitNineCut(bank,core)))fs.writeFileSync(path.join(out,name),source);
console.log(JSON.stringify(check,null,2));
