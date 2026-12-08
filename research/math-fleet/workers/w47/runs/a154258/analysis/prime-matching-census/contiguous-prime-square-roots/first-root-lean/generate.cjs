"use strict";
const fs=require("node:fs"),path=require("node:path");
const data=JSON.parse(fs.readFileSync(path.join(__dirname,"first-root-data.json"),"utf8"));
const root=Number(data.root),out=process.argv[2]||".";fs.mkdirSync(out,{recursive:true});
function save(name,data){fs.writeFileSync(path.join(out,name+".lean"),data)}
const pratt="A154258.KernelPratt",scheme="A154258.FourShell",numbers=new Map,modules=[],manifest=[];
const pName=n=>"fp"+n;
function bits(n){return "["+n.toString(2).split("").reverse().map(q=>q==="1"?"true":"false").join(",")+"]"}
const pre="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace "+scheme+"\n\n";
function node([p,g,factors]){if(p<100)return "theorem "+pName(p)+" : Nat.Prime "+p+" := by norm_num1\n";
 let all=factors.flatMap(([q,e])=>Array(e).fill(q)),o=["theorem "+pName(p)+" : Nat.Prime "+p+" := by","  apply "+pratt+".prime_of_checked "+p+" "+g+" ["+all.join(",")+"] (by decide +kernel)","  · exact @"+pratt+".power_one "+p+" "+g+" ("+p+" - 1) "+bits(p-1)+" (by decide +kernel) (by decide +kernel)"];
 factors.forEach(([q],k)=>{o.push((k?"    ":"  · ")+"have h"+q+" : ("+g+" : ZMod "+p+") ^ (("+p+" - 1) / "+q+") ≠ 1 :=\n      @"+pratt+".power_ne_one "+p+" "+g+" (("+p+" - 1) / "+q+") "+bits((p-1)/q)+" (by decide +kernel) (by decide +kernel)")});
 o.push("    exact ⟨"+all.flatMap(q=>[pName(q),"h"+q]).concat(["True.intro"]).join(", ")+"⟩\n");return o.join("\n")}
const write=(name,deps,body,prints=[])=>{save(name,[...deps].map(d=>"import "+d).join("\n")+"\n\n"+pre+body+"\n"+prints.map(s=>"#print axioms "+s).join("\n")+"\nend "+scheme+"\n");manifest.push({name,deps:[...deps],decls:prints.map(s=>scheme+"."+s)})};
const rows=fs.readdirSync(__dirname).filter(name=>/^first-root-pratt-\d+\.json$/.test(name)).sort().flatMap(name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8")));
for(let i=0;i<rows.length;i+=48){const set=rows.slice(i,i+48),name="FourPratt"+String(i/48).padStart(3,"0"),deps=new Set(["Mathlib","KernelPratt"]);for(const [p,,f] of set){if(p>=100)for(const [q] of f){const dep=numbers.get(q);if(!dep)throw Error("unsorted DAG");if(dep!==name)deps.add(dep)}numbers.set(p,name)}
 write(name,deps,set.map(node).join("\n"),[pName(set.at(-1)[0])]);modules.push(name)}
const f=[0,1];while(f.length<45)f.push(f.at(-1)+f.at(-2));
const input=new Map(data.tuples.map(row=>[row[0],row]));const columns=[];
for(let i=2;i<=33;i++){let deps=new Set(["FourCommon"]),body="";
 const name="FourColumn"+String(i).padStart(2,"0"),goals=[];columns.push(name);
 for(let j=2;j<=17;j++){const u=f[i]+f[j]**2,goal="HasFour "+root+" ("+root+"^2 + Nat.fib "+i+" + Nat.fib "+j+"^2) "+i+" "+j;
  if(u>2*root){goals.push("  · exact False.elim ((by decide +kernel : ¬ ("+root+"^2 + Nat.fib "+i+" + Nat.fib "+j+"^2 < ("+root+"+1)^2)) cap)");continue}
  if(f[i]%2===0&&f[j]%2===0){goals.push("  · exact False.elim ((by decide +kernel : ¬ (Nat.fib "+i+"%2=1 ∨ Nat.fib "+j+"%2=1)) par)");continue}
  const row=input.get(u);if(!row)throw Error("missing row "+u);let ws=[];for(let k=0;k<4;k++){let p=row[2][k];deps.add(numbers.get(p));ws.push("⟨"+p+","+row[1][2*k]+","+row[1][2*k+1]+"⟩")}
  const key="four_"+i+"_"+j;body+="private theorem "+key+" : "+goal+" := by\n  exact ⟨"+ws.join(",")+",by decide +kernel,"+row[2].map(pName).join(",")+"⟩\n\n";goals.push("  · exact "+key);
 }
 let col="column"+i;
 body+="theorem "+col+" (j : ℕ) (hlo : 1<j) (hhi : j<18)\n    (par : Nat.fib "+i+"%2=1 ∨ Nat.fib j%2=1) (cap : "+root+"^2 + Nat.fib "+i+" + Nat.fib j^2 < ("+root+"+1)^2) :\n    HasFour "+root+" ("+root+"^2+Nat.fib "+i+"+Nat.fib j^2) "+i+" j := by\n"+goals.map((s,k)=>"  by_cases eq"+(k+2)+" : j = "+(k+2)+"\n  · subst j\n    "+s.slice(4)).join("\n")+"\n  omega\n";
 write(name,deps,body,[col]);
}
fs.copyFileSync(path.join(__dirname,"FourCommon.lean"),path.join(out,"FourCommon.lean"));fs.copyFileSync(path.join(__dirname,"FourRoot.lean"),path.join(out,"FourRoot.lean"));
const deps=[...columns,numbers.get(root)];
manifest.unshift({name:"FourCommon",deps:["Mathlib"],decls:[]});manifest.push({name:"FourRoot",deps,decls:[scheme+".prime_root",scheme+".four_for_every_input",scheme+".registered_H2_at_2100001"]});fs.writeFileSync(path.join(out,"manifest.json"),JSON.stringify(manifest)+"\n");
