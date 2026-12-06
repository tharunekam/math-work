import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function audit(raw,c5,f3,cyclic){
 const rows=Array.from(raw.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g),m=>Number(m[1]));
 const bits=(n,k)=>Array.from({length:k},(_,i)=>i).filter(i=>(n>>i)&1);
 const sub=(a,b)=>(a&b)===a, adj5=(i,j)=>[1,4].includes((i-j+5)%5), adj8=(i,j)=>[3,4,5].includes((i-j+8)%8);
 function need(ok,why){if(!ok)throw Error(why)}
 const result={supports:8192,c5:0,f3_only:0,outside:0,induced:0,proper_image_masks:0,proper_image_ordered_edges:0,c5_map_restrictions:0,f3_only_surjective_restrictions:0,induced_map_restrictions:0,positive_supports_by_size:{},maximal_by_factor_sizes:{},flat_rows:rows};
 const labeling=[0,2,2,4,0,1,3,3];
 for(let image=0;image<255;image++) {
   const missing=bits(255^image,8)[0],label=i=>labeling[(i+12-missing)%8];
   for(const i of bits(image,8))for(const j of bits(image,8))if(adj8(i,j)){need(adj5(label(i),label(j)),'bad proper image');result.proper_image_ordered_edges++}
   result.proper_image_masks++;
 }
 const seen=[],prods=cyclic.cert.map(x=>x.support);
 function completeProduct(vs){
   const mask=vs.reduce((m,v)=>m|(1<<v),0);
   const twins=new Map();
   for(const v of vs){const row=rows[v]&mask;if(!twins.has(row))twins.set(row,[]);twins.get(row).push(v)}
   if(twins.size!==5)return null;
   const groups=Array.from(twins.values());
   if(!groups.every(g=>groups.filter(h=>((rows[g[0]]>>h[0])&1)).length===2))return null;
   return groups;
 }
 for(let s=0;s<8192;s++){
   const vs=bits(s,13),a=c5.maximal.filter(r=>sub(s,r.support)),b=f3.maximal.filter(r=>sub(s,r.support)),groups=completeProduct(vs);
   need(a.length||!groups,'induced quotient outside C5');
   need(!a.length||b.length,'C5 scope outside F3 tables');
   if(a.length)result.c5++;else if(b.length)result.f3_only++;else result.outside++;
   for(const r of a){
     const labels=r.labels;result.c5_map_restrictions++;
     need(vs.every(i=>vs.every(j=>!((rows[i]>>j)&1)||adj5(labels[i],labels[j]))),'bad forward C5 on '+s);
     const iso=new Set(vs.map(i=>labels[i])).size===5&&vs.every(i=>vs.every(j=>Boolean((rows[i]>>j)&1)===adj5(labels[i],labels[j])));
     if(iso)result.induced_map_restrictions++;
     if(groups)need(iso,'an induced nonempty C5 product has noninduced alternative map');
   }
   if(!a.length)for(const r of b){
     need(new Set(vs.map(i=>r.labels[i])).size===8,'F3 only misses a class');
     need(vs.every(i=>vs.every(j=>!((rows[i]>>j)&1)||adj8(r.labels[i],r.labels[j]))),'bad F3');
     result.f3_only_surjective_restrictions++;
   }
   need(Boolean(groups)===prods.includes(s),'literal twin quotient disagrees with exact equality registry '+s);
   if(groups){seen.push(s);result.induced++;result.positive_supports_by_size[vs.length]=(result.positive_supports_by_size[vs.length]||0)+1}
 }
 const maximal=seen.filter(s=>!seen.some(t=>t!==s&&sub(s,t)));
 need(maximal.length===42&&maximal.every(s=>cyclic.maximal.includes(s)),'maximal mismatch');
 for(const s of maximal){
   const key=completeProduct(bits(s,13)).map(g=>g.length).sort((a,b)=>a-b).join(',');
   result.maximal_by_factor_sizes[key]=(result.maximal_by_factor_sizes[key]||0)+1;
 }
 need(result.c5===7638&&result.f3_only===434&&result.outside===120&&result.induced===324,'scope mismatch');
 const bySupport=new Map(cyclic.cert.map(x=>[x.support,x]));
 const neighbors=new Map(maximal.map(m=>[m,[]]));
 const dimensions={};
 let empty=0;
 for(const [i,a] of maximal.entries())for(const b of maximal.slice(i+1)){
   const common=a&b, ca=bySupport.get(a).classes.map(x=>x&common), cb=bySupport.get(b).classes.map(x=>x&common);
   need(ca.every(x=>x!==0)===cb.every(x=>x!==0)&&ca.every(x=>x!==0)===bySupport.has(common),"wrong intersection");
   if(!bySupport.has(common)){empty++;continue}
   need(ca.sort((a,b)=>a-b).every((x,t)=>x===cb.sort((a,b)=>a-b)[t]),"different fiber partitions on common face");
   const d=bits(common,13).length-5;dimensions[d]=(dimensions[d]||0)+1;
   neighbors.get(a).push(b);neighbors.get(b).push(a);
 }
 const visited=new Set(),sizes=[];
 for(const m of maximal)if(!visited.has(m)){
   const stack=[m];visited.add(m);let n=0;
   while(stack.length){n++;const p=stack.pop();for(const q of neighbors.get(p))if(!visited.has(q)){visited.add(q);stack.push(q)}}
   sizes.push(n);
 }
 result.maximal_intersections={empty,dimensions,components:sizes};
 result.euler_characteristic=Object.entries(result.positive_supports_by_size).reduce((sum,[k,v])=>sum+((-1)**(Number(k)-5))*v,0);
 return result;
}
const sha=s=>createHash("sha256").update(s).digest("hex");
const inputs=process.argv.slice(2).map(p=>readFileSync(p,"utf8"));
if(inputs.length!==4||inputs.some((s,i)=>sha(s)!==["680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b","223b21d6b196ab5db5c8e39b6c9f0d6e5a364650544e13b919e124f745018d85","bb1f731696054d8f2d23ef61f07866f7439e2485b228051b88be70610eb47b8d","5614a658303066b712cbd7391fa018cc8da286fca1bc1183c08b12a07b2af4d9"][i]))throw Error("Four SHA-bound files required in this order: C00PrimitiveGuard.lean cyclic-homomorphisms.json andrasfai-supports.json cyclic-fibres.json");
console.log(JSON.stringify(audit(inputs[0],...inputs.slice(1).map(s=>JSON.parse(s))),null,2));
