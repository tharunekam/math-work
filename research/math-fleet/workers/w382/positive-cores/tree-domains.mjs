import {readFileSync,writeFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
function fullDomain(lines,population){
 const half=(1n<<45n)-1n,rows=[],bits=Array.from({length:45},(_,i)=>1n<<BigInt(i));
 const card=m=>{let n=0;while(m){m&=m-1n;n++;}return n;};
 for(const [width,cap] of [[4,3],[12,8],[18,11],[24,14]])
  for(let step=1;(width-1)*step<90;step++)
   for(let start=0;start+(width-1)*step<90;start++){
    let m=0n;for(let j=0;j<width;j++)m|=1n<<BigInt(start+j*step);
    const right=m>>45n;if(right)rows.push({points:bits.map((b,i)=>m&b?i:-1).filter(i=>i>=0),right,cap});
   }
 const output=[];
 for(const [index,[m,t]] of lines.entries()){
  const constraints=[];let must=0n;
  function walk(t,yes,no){
   if(t[0]==='s'){const b=bits[t[1]];walk(t[2],yes|b,no);walk(t[3],yes,no|b);return;}
   const weights=Array(45).fill(0);let union=0n,fee=0;
   for(const id of t[2]){const r=rows[id];for(const x of r.points)weights[x]++;union|=r.right;fee+=r.cap-card(yes&r.right);}
   const requirement=t[1]===0?fee+1:fee+card(yes)+card(half&~(yes|no|union))-(40-population);
   if(requirement<=0)return;
   const slack=weights.reduce((a,b)=>a+b,0)-requirement;
   if(slack<0)throw Error("unmeetable");
   weights.forEach((w,i)=>{if(w>slack)must|=bits[i];});
   constraints.push({weights,requirement});
  }
  walk(t,0n,0n);if((must&BigInt(m))!==must)throw Error("required bits missing");
  output.push({index,prefix:m,must:Number(must),required_sites:card(must),constraints});
 }
 return output;
}
function classifiedDomains(input,population){
 const board=Array.from({length:45},(_,i)=>i),bits=board.map(i=>1n<<BigInt(i));
 const rows=[],links=board.map(()=>[]);
 for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
   const p=[a,a+d,a+2*d,a+3*d],m=p.reduce((h,x)=>h|bits[x],0n);
   rows.push(m);for(const x of p)links[x].push(m^bits[x]);
 }
 const memberships=new Map(),stats=[];
 for(const record of input){
  const must=BigInt(record.must),w=record.constraints.map(c=>({w:c.weights,r:c.requirement}));
  let calls=0,n=0;const produced=new Set();
  function search(yes,possible,chosen){
   calls++;if(chosen>population||rows.some(m=>(m&yes)===m))return;
   const need=population-chosen,pool=possible.filter(i=>!links[i].some(m=>(m&yes)===m));
   if(pool.length<need)return;
   const current=board.filter(i=>yes&bits[i]),forced=new Set(),scores=new Float64Array(45);
   for(const c of w){
    const have=current.reduce((a,i)=>a+c.w[i],0);
    if(have>=c.r)continue;
    const ord=pool.slice().sort((a,b)=>c.w[b]-c.w[a]),high=ord.slice(0,need);
    const max=have+high.reduce((a,i)=>a+c.w[i],0),delta=max-c.r;
    if(delta<0)return;
    const repl=ord.length>need?c.w[ord[need]]:0;
    for(const i of high)if(c.w[i]-repl>delta)forced.add(i);
    for(const i of pool)scores[i]+=c.w[i]/(delta+1);
   }
   if(!need){const val=Number(yes);if(produced.has(val))throw Error("duplicate visit");produced.add(val);n++;if(!memberships.has(val))memberships.set(val,[]);memberships.get(val).push(record.index);return;}
   if(pool.length===need)for(const i of pool)forced.add(i);
   if(forced.size){
    let added=0n;for(const i of forced)added|=bits[i];
    search(yes|added,pool.filter(i=>!forced.has(i)),chosen+forced.size);return;
   }
   const x=pool.reduce((a,b)=>scores[b]>scores[a]?b:a),rest=pool.filter(i=>i!==x);
   search(yes|bits[x],rest,chosen+1);search(yes,rest,chosen);
  }
  search(must,board.filter(i=>!(bits[i]&must)),record.required_sites);
  if(!produced.has(record.prefix))throw Error("source domain omitted");
  stats.push({id:record.index,must:record.must,required:record.required_sites,profiles:n,nodes:calls});
 }
 const masks=[...memberships.keys()].sort((a,b)=>a-b);
 return {stats,masks,assignments:masks.map(m=>memberships.get(m)[0]),incidences:stats.reduce((a,b)=>a+b.profiles,0)};
}
const [kind,kString,output,assignments]=process.argv.slice(2),k=Number(kString);
if(!((kind==="spread"&&k===21)||(kind==="erasures"&&(k===21||k===22))))throw Error("dataset");
const path=kind==="spread"?"../erasures/spread21/physical-trees.jsonl.gz":"../erasures/trees-"+k+".jsonl.gz";
const compressed=readFileSync(new URL(path,import.meta.url)),raw=gunzipSync(compressed);
const sha=bytes=>createHash("sha256").update(bytes).digest("hex");
if(kind==="spread"){
 const origin=JSON.parse(readFileSync(new URL("../erasures/spread21/receipt.json",import.meta.url)));
 if(sha(raw)!==origin.trace_sha256)throw Error("trace identity");
}else{
 const origin=JSON.parse(readFileSync(new URL("../erasures/receipt.json",import.meta.url))).find(q=>q.prefix_population===k);
 if(sha(compressed)!==origin.sha256["trees-"+k+".jsonl.gz"])throw Error("trace identity");
}
const source=raw.toString().trim().split("\n").map(JSON.parse),domains=classifiedDomains(fullDomain(source,k),k);
const digest=xs=>sha(xs.join("\n")+"\n");
const result={population:k,trees:domains.stats.length,distinct:domains.masks.length,incidences:domains.incidences,search_nodes:domains.stats.reduce((s,x)=>s+x.nodes,0),decimal_catalogue_sha256:digest(domains.masks),chosen_source_sha256:digest(domains.assignments),per_tree:domains.stats,ordinary_lean:false};
writeFileSync(output,JSON.stringify(result)+"\n");
writeFileSync(assignments,domains.masks.map((m,j)=>m+" "+domains.assignments[j]).join("\n")+"\n");
console.log(JSON.stringify({...result,per_tree:undefined}));