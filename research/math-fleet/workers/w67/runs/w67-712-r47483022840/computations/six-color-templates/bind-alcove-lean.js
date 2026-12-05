"use strict";
function bindSources(c,data,source){
 function must(b,msg){if(!b)throw Error(msg);}
 const ranks=data.match(/def catalog : List RankWord :=\s*\[([\s\S]*?)\]\s*private def enumerate/);
 must(ranks,"catalog");const words=[...ranks[1].matchAll(/⟨([0-9,]+)⟩/g)].map(m=>m[1].split(",").map(Number));
 must(JSON.stringify(words)===JSON.stringify(c.cells.map(x=>x.seq)),"Lean rank order");
 const begin=source.indexOf("private theorem prefix_coverage"),end=source.indexOf("/-- Every point",begin),
       lines=source.slice(begin,end).split("\n"),s=["0","a","b","c","d","e"];
 const iof=v=>s.indexOf(v);
 function aff(v){
   const terms=v.match(/[+-]?(?:[abcde]|\d+)/g);must(terms&&terms.join("")===v,"unsupported arithmetic "+v);
   const r=Array(6).fill(0);for(const t of terms){const k=t.replace(/^[+-]/,""),sign=t[0]==="-"?-1:1;
     if(iof(k)>0)r[iof(k)]+=sign;else r[0]+=sign*(+k);}return r;
 }
 function target(edge){const [i,j,k]=edge,r=[k,0,0,0,0,0];if(i)r[i]++;if(j)r[j]--;return r;}
 let closed=0,branches=0,pos=lines.findIndex(t=>t.includes("rcases le_total")),facets=0;
 for(let i=0;i<c.initial.length;i++){const [a,b,k]=c.initial[i],v=k<0?"("+k+")":String(k);
    must(lines.some(x=>x.trim()==="(h"+i+" : "+s[b]+" - "+s[a]+" ≤ "+v+")"),"missing domain row "+i);}
 function go(t,keys,depth){
   const line=lines[pos++].replace(/^[\s·]+/,"");
   if(t.id===undefined){const [a,b,k]=t.v,v=k<0?"("+k+")":String(k),z="s"+depth;
     must(line==="rcases le_total ("+s[b]+"-"+s[a]+") ("+v+" : ℝ) with "+z+" | "+z,"wrong split "+line);
     branches++;go(t.left,[...keys,z],depth+1);go(t.right,[...keys,z],depth+1);return;}
   const m=line.match(/^place_alcove ⟨([0-9,]+)⟩ weights ⟨([^⟩]+)⟩ using$/);must(m,"wrong leaf "+line);
   const cell=c.cells[t.id];must(m[1]===cell.seq.join(","),"wrong leaf word");let p=0;
   for(const term of m[2].split(",")){must(JSON.stringify(aff(term))===JSON.stringify(target(cell.facets[p++])),"wrong gap");facets++;}
   must(p===6,"missing gap");
   const assumptions=[...lines[pos++].matchAll(/by linarith only \[([^\]]*)\]/g)].map(z=>z[1]);
   must(JSON.stringify(assumptions)===JSON.stringify(t.witness.map(path=>path.map(i=>keys[i]).join(","))),"wrong premises");
   closed++;
 }
 go(c.tree,c.initial.map((_,i)=>"h"+i),0);
 must(closed===66&&branches===65&&facets===396,"total");
 return {catalog:words.length,closed_branches:closed,wall_comparisons:branches,
  exact_symbolic_barycentric_formulas:facets,certificate_premises_reproduced:facets};
}
const fs=require("node:fs");
const [c,d,s]=process.argv.slice(2);
console.log(JSON.stringify(bindSources(JSON.parse(fs.readFileSync(c,"utf8")),fs.readFileSync(d,"utf8"),fs.readFileSync(s,"utf8")),null,2));
