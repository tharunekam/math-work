import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
function generateCliqueModules(seed,levels) {
  const files=[["SignatureCliques",null]], families={};
  const L=s=>"["+s.join(",")+"]";
  for(const [tag,label] of [["012323","A"],["012324","B"]]){
    const groups={};
    for(let m=5;m<=9;m++){
      const rows=m===5?seed[tag]:levels.cards[m+4][tag];
      const map=new Map();
      for(const [asc] of rows){
        const u=asc.slice().reverse(),a=u[0],tail=u.slice(1),k=tail.join(",");
        if(!map.has(k))map.set(k,{tail,heads:[]});
        map.get(k).heads.push(a);
      }
      groups[m]=Array.from(map.values()).sort((a,b)=>a.tail.join(",")<b.tail.join(",")?-1:a.tail.join(",")>b.tail.join(",")?1:0);
      for(const g of groups[m])g.heads.sort((a,b)=>a-b);
    }
    const dataName="SignatureData"+label,ns="Erdos132.SignatureCliques."+label,aliases={};
    let data="module\nprelude\npublic import SignatureCliques\n@[expose] public section\nnamespace "+ns+"\n\n";
    for(let m=5;m<=9;m++){
      aliases[m]=[];
      for(let off=0;off<groups[m].length;off+=22){
        const key="rows"+m+"_"+String(aliases[m].length).padStart(2,"0");
        aliases[m].push(key);
        data+="def "+key+" : Bank := [\n"+groups[m].slice(off,off+22).map(g=>"  ("+L(g.tail)+","+L(g.heads)+")").join(",\n")+"]\n\n";
      }
      data+="def stage"+m+" : Bank := "+(aliases[m].length?aliases[m].join(" ++ "):"[]")+"\n\n";
    }
    data+="end "+ns+"\n";files.push([dataName,data]);
    const gradeModules=[];
    for(let m=5;m<=8;m++){
      for(let i=0;i<aliases[m].length;i++){
        const row=aliases[m][i],name="Signature"+label+m+"Page"+String(i).padStart(2,"0");
        const theorem="check"+m+"_"+String(i).padStart(2,"0");
        files.push([name,"module\nprelude\npublic import "+dataName+"\npublic section\nnamespace "+ns+
          "\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0\ntheorem "+theorem+" : "+row+".all (checkGroup stage"+m+" stage"+(m+1)+") = true := by decide +kernel\nend "+ns+"\n#print axioms "+ns+"."+theorem+"\n"]);
        gradeModules.push(name);
      }
    }
    let aggregate="module\nprelude\n"+gradeModules.map(n=>"public import "+n).join("\n")+"\npublic section\nnamespace "+ns+"\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0\n";
    for(let m=5;m<=8;m++){
      const checks=aliases[m].map((_,i)=>"check"+m+"_"+String(i).padStart(2,"0"));
      aggregate+="theorem pass"+m+" : stage"+m+".all (checkGroup stage"+m+" stage"+(m+1)+") = true := by\n  change ("+aliases[m].join(" ++ ")+").all (checkGroup stage"+m+" stage"+(m+1)+") = true\n";
      if(checks.length===1)aggregate+="  exact "+checks[0]+"\n\n";
      else aggregate+="  simp only [List.all_append,"+checks.join(",")+",Bool.true_and]\n\n";
      aggregate+="theorem covers"+(m+1)+" : Complete "+(m+1)+" stage5 stage"+(m+1)+
        " := advance (by decide) stage5 stage"+m+" stage"+(m+1)+" "+(m===5?"(base_complete stage5)":"covers"+m)+" pass"+m+"\n\n";
    }
    aggregate+="theorem no_nine_exteriors (s : Tuple) (size : s.length = 9) (order : s.Pairwise (·>·)) (h : Supported stage5 s) : False := by\n"+
      "  have hit := covers9 s size order h\n  cases s with\n  | nil => simp at size\n  | cons x xs => exact Bool.noConfusion hit\n\nend "+ns+"\n"+
      ["covers6","covers7","covers8","no_nine_exteriors"].map(x=>"#print axioms "+ns+"."+x).join("\n")+"\n";
    files.push(["Signature"+label+"All",aggregate]);
    families[label]={groups:Object.fromEntries(Object.entries(groups).map(([k,v])=>[k,v.length])),modules:gradeModules.length};
  }
  return {files,families};
}
const here=path.dirname(fileURLToPath(import.meta.url));
const base=path.join(here,"..");
const output=process.argv[2];
if(!output)throw Error("expected an output directory");
fs.mkdirSync(output,{recursive:true});
const digest=(s)=>createHash("sha256").update(s).digest("hex");
const manifest=JSON.parse(fs.readFileSync(path.join(here,"kernel-sources.json"),"utf8"));
const rows=fs.readFileSync(path.join(base,"five-face-anchors.json"),"utf8");
const levels=fs.readFileSync(path.join(base,"sorted-deck-10-through-13.json"),"utf8");
if(digest(rows)!==manifest.sources.five_face_anchors||digest(levels)!==manifest.sources.ten_through_thirteen)throw Error("input digest mismatch");
const data=generateCliqueModules(JSON.parse(rows),JSON.parse(levels));
data.files[0][1]=fs.readFileSync(path.join(here,"SignatureCliques.lean"),"utf8");
for(const [m,s] of data.files){
  if(digest(s)!==manifest.modules[m])throw Error("source hash mismatch: "+m);
  fs.writeFileSync(path.join(output,m+".lean"),s);
}
if(data.files.length!==Object.keys(manifest.modules).length)throw Error("incomplete module closure");
console.log(JSON.stringify(data.families));
