function emitAdjacent(raw,low=raw.low,high=raw.high){
 if(low<raw.low||high>raw.high||low>high)throw Error("subinterval");
 const prefix="Adj"+low+"X"+high,namespace="A154258.AdjacentEight."+prefix;
 const rows=raw.rows.filter(([m])=>m>=low&&m<=high),dictionary=new Map(raw.certificates.map(row=>[row[0],row])),used=new Set,files={};
 function add(p){if(used.has(p))return;const row=dictionary.get(p);if(!row)throw Error("missing Lucas node");row[2].forEach(add);used.add(p)}
 for(const [m,rs] of rows)for(const row of rs)add(row[3]);
 const numbers=[...used].sort((a,b)=>a-b),moduleOf=new Map();
 function header(modules){return [...new Set(["AdjacentEightKernel",...modules])].map(m=>"import "+m).join("\n")+"\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace "+namespace+"\n\n"}
 const close="\nend "+namespace+"\n";
 const known=qs=>qs.length?"⟨"+qs.map(q=>"p"+q).concat(["True.intro"]).join(",")+"⟩":"True.intro";
 for(let i=0;i<numbers.length;i+=96){const block=numbers.slice(i,i+96),name=prefix+"P"+String(i/96).padStart(3,"0"),imports=new Set,decl=[];
   for(const p of block){const [_,g,qs]=dictionary.get(p);for(const q of qs){const mod=moduleOf.get(q);if(!mod)throw Error("order");if(mod!==name)imports.add(mod)}moduleOf.set(p,name);
     if(!g)decl.push("theorem p"+p+" : Nat.Prime "+p+" := by decide +kernel");
     else decl.push("theorem p"+p+" : Nat.Prime "+p+" :=\n  prime_packet (g:="+g+") (width:="+(p.toString(2).length+1)+") (qs:=["+qs.join(",")+"])\n    "+known(qs)+" (by decide +kernel)")}
   files[name+".lean"]=header(imports)+decl.join("\n\n")+close}
 function divisor(n){for(let d=2;d*d<=n;d++)if(n%d===0)return d;throw Error("missing prime root "+n)}
 const intervals=[];
 let blocks=[];
 if(!rows.length||rows[0][0]>low)intervals.push({lo:low,hi:rows.length?rows[0][0]-1:high,root:null});
 rows.forEach(([m,rs],i)=>intervals.push({lo:m,hi:i+1<rows.length?rows[i+1][0]-1:high,root:rs}));
 for(let i=0;i<intervals.length;i+=10){let imports=new Set,decl=[],current=intervals.slice(i,i+10);const name=prefix+"R"+String(i/10).padStart(3,"0");
  for(const {lo:a,hi:b,root:rs} of current){const nums=rs?.map(e=>e[3])??[];nums.forEach(n=>imports.add(moduleOf.get(n)));
    let q="";if(rs){q+="private def table"+a+" : List Entry := ["+rs.map(e=>"⟨"+e.join(",")+"⟩").join(",")+"]\n";
      q+="private theorem at"+a+" : Packed "+a+" :=\n  packed_of_table table"+a+" (by decide +kernel) "+known(nums)+" (by decide +kernel)\n\n"}
    q+="theorem span"+a+" {m : ℕ} (lo : "+a+" ≤ m) (hi : m < "+(b+1)+") (prime : Nat.Prime m) : Packed m := by\n";
    let start=a;if(rs){q+="  by_cases same : m = "+a+"\n  · simpa only [same] using at"+a+"\n  · ";start++}else q+="  ";
    const ds=[];for(let n=start;n<=b;n++)ds.push(divisor(n));
    if(ds.length)q+="exact False.elim (no_prime_in_gap (start:="+start+") (ds:=["+ds.join(",")+"]) (by decide +kernel) (by omega) hi prime)";
    else q+="omega";decl.push(q)}
  files[name+".lean"]=header(imports)+decl.join("\n\n")+close;blocks.push(name)}
 const decl=[],endpoint=prefix+"Complete";
 function join(i,j){const lo=intervals[i].lo,hi=intervals[j].hi+1;if(i===j)return "span"+lo;const k=(i+j)>>1,cut=intervals[k+1].lo,a=join(i,k),b=join(k+1,j),name="join"+lo+"X"+hi;
 decl.push("private theorem "+name+" {m : ℕ} (lo : "+lo+" ≤ m) (hi : m < "+hi+") (prime : Nat.Prime m) : Packed m := by\n  by_cases h : m < "+cut+"\n  · exact "+a+" lo h prime\n  · exact "+b+" (by omega) hi prime");return name}
 const top=join(0,intervals.length-1);
 files[endpoint+".lean"]=header(blocks)+decl.join("\n\n")+"\n\ntheorem every_prime_root {m : ℕ} (lo : "+low+" ≤ m) (hi : m ≤ "+high+") (prime : Nat.Prime m) : Packed m :=\n  "+top+" lo (by omega) prime\n\n#print axioms every_prime_root\n"+close;
 return {files,endpoint,prime_nodes:used.size,prime_roots:rows.length}
}
module.exports={emitAdjacent};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const [input,output,lo,hi]=process.argv.slice(2);const raw=JSON.parse(fs.readFileSync(input,'utf8'));const x=emitAdjacent(raw,lo?Number(lo):raw.low,hi?Number(hi):raw.high);fs.mkdirSync(output,{recursive:true});for(const [name,s] of Object.entries(x.files))fs.writeFileSync(path.join(output,name),s);console.log(x.endpoint,x.prime_nodes,x.prime_roots);}
