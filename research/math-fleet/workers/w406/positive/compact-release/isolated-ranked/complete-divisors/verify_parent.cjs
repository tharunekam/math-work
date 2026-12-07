#!/usr/bin/env node
"use strict";
// Replay the emitted candidate's literal gcd products, checking it against each original decision before consumption.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const [repo,output,weightedOutput]=process.argv.slice(2);
if(!repo||!output)throw Error("Usage: node verify_parent.cjs <math-work repository> <receipt.json>");
const inputs=new Map();for(const f of require("./verification-inputs.json")){const b=fs.readFileSync(path.join(repo,f.path));if(crypto.createHash("sha256").update(b).digest("hex")!==f.sha256)throw Error("input "+f.path);inputs.set(f.key,b.toString("utf8"));}
const load=k=>{if(!inputs.has(k))throw Error("missing "+k);return inputs.get(k);};
function compareWhole(load, limit, checkpoint, clocks = Date.now) {
 const inputs = new Map();
 const imp=name=>{if(name==="node:fs"||name==="node:crypto")return {};if(name==="./linear_prices.cjs")return {proposePrices(){throw Error("unexpected search")}};if(!inputs.has(name))throw Error("missing "+name);return inputs.get(name)};
 const mod=(name,source,locals={})=>{const m={exports:{}};new Function("module","require",...Object.keys(locals),source.replace(/^#![^\n]*\n/,""))(m,imp,...Object.values(locals));inputs.set(name,m.exports);return m.exports};
 const file=load("fullscope-0"),packet=load("direct-full-0"),meta=JSON.parse(load("fullscope-3"));
 const high=mod("./high_horizon.cjs",load("cloud-profile-high_horizon.cjs").replace("if (primeCache.has(n)) return primeCache.get(n);","if (primeCache.has(n)) return primeCache.get(n); if(primeCache.size>48000)primeCache.clear();"));
 const chk=mod("./high47.cjs",load("cloud-profile-high47.cjs"));
 const Buffer={from:s=>Uint8Array.from(s.match(/../g).map(v=>parseInt(v,16))),concat:parts=>{const u=new Uint8Array(parts.reduce((n,p)=>p.length+n,0));let i=0;for(const p of parts){u.set(p,i);i+=p.length}return u}};
 const needle="    const children=eligible.filter(t=>t.q<z).map(t=>({";
 let deg=load("cloud-profile-47-degree-replay.cjs");if(deg.split(needle).length!==2)throw Error("degree anchor");deg=deg.replace(needle,"    if(this.observe)this.observe(st,parent,{b,rows,eligible,tag,literal,mode,H,scale,floor,twice,z});\n"+needle);
 const reader=new (mod("./degree",deg,{Buffer}).DegreeReader)(packet,meta);
 if(checkpoint.position)[reader.bit,reader.byte,reader.index,reader.next]=checkpoint.position;
 const orig=load("cloud-profile-verify_847.cjs");
 const base=mod("./base",orig.replace("memo.set(q,val);return val;","if(memo.size>=65536)memo.clear(); memo.set(q,val);return val;")).arithmetic(file);
 const list=(s,name)=>s.split("private def "+name+" : Array ℕ := #[")[1].split("]")[0].split(",").map(v=>v.trim()).filter(Boolean).map(BigInt);
 const candidate=load("whole-divisor-shared-first"),local=list(candidate,"w47FactorBins");
 const definition=candidate.slice(candidate.indexOf("private def parentRetained"),candidate.indexOf("private def isComp (q"));
 const global=BigInt(definition.match(/let g := Nat.gcd q (0x[\da-f]+)/)[1]);
 const covers=Array.from(definition.matchAll(/hasProper q \(Nat.gcd q (0x[\da-f]+)\)/g),m=>BigInt(m[1]));
 const excludes=new Set(Array.from(definition.split("private def w47Residual")[0].matchAll(/Nat.beq q (\d+)/g),m=>BigInt(m[1])));
 if(local.length!==251||covers.length!==3||excludes.size!==4)throw Error("candidate classifier structure differs");
 if(definition.match(/and \(not \(parentRetained q\)\)/g)?.length!==1||!definition.includes("or (hasProper q g) (or (hasProper q h)")||!definition.includes("and (or (Nat.beq g q) (Nat.beq h q))"))throw Error("candidate classifier guards differ");
 const targetTail="namespace MathFleet.W114.ZeroThree.Branch61Compact";
 if(candidate.slice(candidate.indexOf(targetTail))!==file.slice(file.indexOf(targetTail)))throw Error("changed certificate data or target");
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const seen=new Map(),missed=new Map(checkpoint.missing),extra=new Map(checkpoint.extra),counter=checkpoint.counters;
 const origBins=list(file,"w47FactorBins"),A=list(file,"w47BloomA"),B=list(file,"w47BloomB");
 const prim=BigInt(file.match(/private def PRIM : ℕ :=\s*(\d+)/)[1]);
 const pow=(b,e,m)=>{let v=1n;while(e){if(e&1n)v=v*b%m;b=b*b%m;e>>=1n;}return v;};
 const bit=(a,m,q)=>{const k=q%m;return ((a[Number(k/128n)]>>k%128n)&1n)===1n;};
 function predecessorMetrics(q,expected){
   const events=[];let answer=q>13n&&[3n,5n,7n,11n,13n].some(p=>q%p===0n);
   if(!answer){
     const g=gcd(q,prim*origBins[Number(q%251n)]);answer=g>1n&&g<q;events.push("old_gcd_lookup");
     if(!answer){
       let slow=q<=1n||g===q;
       if(!slow){events.push("old_bloom_A");if(bit(A,32611n,q)){events.push("old_bloom_B");slow=bit(B,32423n,q);}}
       if(slow){
         events.push("old_slow_test");answer=q<=1n||(q>499n&&gcd(q,prim)!==1n);
         if(!answer&&q<1n<<128n&&(q<=499n||q>249001n)){
           if(q>2n){events.push("old_fermat_base2");answer=pow(2n,q-1n,q)!==1n;}
           if(!answer&&q>3n){events.push("old_fermat_base3");answer=pow(3n,q-1n,q)!==1n;}
         }
       }
     }
   }
   if(answer!==expected)throw Error("old operation trace supply changed "+q);
   return events;
 }
 function probe(q){
   counter.calls++;let row=seen.get(q);
   if(!row){const old=base.comp(q),good=n=>1n<n&&n<q;let phase="small",next=q>13n&&[3n,5n,7n,11n,13n].some(p=>q%p===0n);
     if(!next&&excludes.has(q))phase="prior_retained";
     else if(!next){
       phase="shared_gcd";const g1=gcd(q,global);next=good(g1);
       if(!next){phase="local_gcd";const g2=gcd(q,local[Number(q%251n)]);next=good(g2);
         if(!next&&(g1===q||g2===q)){let i=0;for(const d of covers){i++;if(good(gcd(q,d))){phase="separating_gcd_"+i;next=true;break;}}}
         if(!next)phase="retained";
       }
     }
     row=[old,next,phase,predecessorMetrics(q,old)];if(seen.size>=65536)seen.clear();seen.set(q,row);
   }
   if(row[0]!==row[1])throw Error("candidate classification differs at "+q);
   if(checkpoint.frequency&&row[2]!=="small"){const key=String(q),counts=checkpoint.frequency;counts[key]=counts[key]===undefined?2+Number(row[1]):counts[key]+2;}
   counter[row[2]]=(counter[row[2]]||0)+1;for(const key of row[3])counter[key]=(counter[key]||0)+1;return row[1];
 }
 const ar=mod("./probe",orig.replace("return {price, successor, metrics, parseList, comp};","return {price,successor,metrics,parseList,comp:probe};").replace("  function comp(q) {","  function originalComp(q) {").replace("  const min=","  const comp=probe;\n  const min="),{probe}).arithmetic(file);
 const num=mod("./numerics",load("fullscope-1")).canonicalNumerics(probe);
 const rank=new Map(JSON.parse(load("whole-q-4")).selected);
 let args;reader.observe=(st,parent,obj)=>args=obj;
 function positive(st,row,xs,prices){
   const z=BigInt(row.z),H=BigInt(row.H),M=BigInt(row.scale),D=BigInt(st.D),lo=(BigInt(st.b)+1n<z?BigInt(st.b)+1n:z),lim=H>z-1n?H:z-1n;
   let children=[];
   const g=(i,p,a,used,omitted)=>{
     if(i<xs.length){g(i+1,p,a,used,[...omitted,xs[i]]);if(p*xs[i]<=lim+1n)g(i+1,p*xs[i],a+prices[i+1],true,omitted);return;}
     for(let j=0;j<=st.c+1;j++){
       let v=2n*3n**BigInt(j)*p,q=v-1n;
       if(j>=1&&lo<=q&&q<=lim&&q%2097152n===1n&&!probe(q))throw Error("positive congruence");
       if(j>st.c) continue;const charge=BigInt(j)*prices[0]+a;
       for(let k=1;v<=lim+1n;k++,v*=2n){
         q=v-1n;
         if((j||used)&&q<=H&&2n*M>charge*(q-1n)&&q>=z&&!probe(q))throw Error("positive price");
         if(BigInt(st.b)<q&&q<z&&q!==23n&&q!==137n&&q!==547n&&!probe(q))
           children.push([q,st.c-j,D*(1n<<BigInt(k)),[q,...omitted].sort((a,b)=>a<b?-1:a>b?1:0)]);
       }
     }
   };g(0,1n,0n,false,[]);return children.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
 }

if(checkpoint.outer) {
 const core=file.split("namespace MathFleet.W114.ZeroThree.Branch61Compact")[1].split("end MathFleet.W114.ZeroThree.Branch61Compact")[0];
 const dict=list(core,"factors"), l=(xs)=>xs.split(",").filter(Boolean).map(BigInt);
 const cutoffs=l(core.match(/private def cutoffs[^\n]+#\[([^\n]*?)\]/)[1]);
 const explicit=[...core.match(/private def explicitPrices[^\n]+#(\[\[[^\n]*\]\])/)[1].matchAll(/\[([0-9,]+)\]/g)].map(v=>l(v[1]));
 const text=load("whole61-0");const helper=text.slice(text.indexOf("const minimum"),text.indexOf("export function readCertificates")).replace("export function","function");
 const recover=new Function(helper+";return recoverPrices;")();
 const visited=new Map(), stat={groups:0,nodes:0,priced:0,terminal:0,edges:0,links:0,largest:0};
 const key=(lv,b,D,xs)=>[lv,b,D,...xs].join("/");
 const outerRows=core.split("\n").filter(v=>/^def (?:p|cut)\d+ := (?:cut |packetCut )/.test(v));
 for(const line of outerRows){
   const m=line.match(/^def (\w+) := (cut|packetCut) (\S+) (\S+) \[(.*?)\]$/);if(!m)throw Error("outer declaration");
   const [name,ctor,arg,c]=m.slice(1),ids=Array.from(m[5].matchAll(/A (\w+)/g),v=>v[1]);
   let s;if(ctor==="cut"){const code=BigInt(arg);let p=code/16384n;const xs=[];while(p){const i=p%128n;if(!i||i>BigInt(dict.length))throw Error("invalid factor");xs.push(dict[Number(i)-1]);p/=128n;}if(xs.length>9)throw Error("factor fuel");s=[Number(code%64n),xs.reduce((a,b)=>a>b?a:b,0n),1n<<(code/64n%256n),xs];}
   else{const f=arg.match(/^\((\d+),(\d+),(\d+),\[([\d,]+)\]\)$/);if(!f)throw Error("literal state");s=[Number(f[1]),BigInt(f[2]),BigInt(f[3]),l(f[4])];}
   const cut=new Set(ids.map(id=>{if(!visited.has(id))throw Error("forward edge");return visited.get(id)})); const used=new Set();let cursor=BigInt(c),here=0;
   function walk(level,b,D,xs){
     const k=key(level,b,D,xs);if(cut.has(k)){used.add(k);stat.links++;return}here++;stat.nodes++;
     const twice=6n*xs.reduce((a,b)=>a*b,1n);
     if(level<=0)throw Error("invalid zero level");
     if(D>=twice){stat.terminal++;return;}
     const flags=cursor%2048n;cursor/=2048n;const code=Number(flags%256n),mode=Number(flags/256n%4n),z=code?cutoffs[code-1]:b+1n;
     const gap=twice-D,ceil=(a,b)=>(a+b-1n)/b,maximum=(a,b)=>a>b?a:b;
     const H=maximum(1024n,maximum(4n*(b+1n),ceil(128n*BigInt(xs.length+1)*twice,gap)))*(flags<1024n?1n:16n);
     const M=1n<<BigInt(23+ceil(twice,gap).toString(2).length);
     const prices=mode===3?explicit[Number(cursor%64n)]:recover(xs,z,H,M,mode,probe);
     if(mode===3)cursor/=64n;const err=ar.price(b,D,xs,z,H,M,prices);if(err)throw Error("outer "+err+" "+k);stat.priced++;
     const ch=ar.successor(b,D,xs,z);stat.edges+=ch.length;for(const child of ch)walk(level-1,...child);
   }
   walk(...s);if(cursor!==0n||cut.size!==used.size)throw Error("outer cursor/cut");stat.largest=Math.max(stat.largest,here);visited.set(name,key(...s));stat.groups++;
 }
 if(stat.groups!==171||stat.nodes!==3063||stat.priced!==2351||stat.edges!==3059||stat.largest!==24)throw Error("incomplete outer61");
 const small=file.split("namespace MathFleet.W114.SmallForest")[1].split("end MathFleet.W114.SmallForest")[0];
 const states=new Map(Array.from(small.matchAll(/private def s(\d+) : Child := \((\d+),(\d+),(\d+),\[([\d,]+)\]\)/g),g=>[Number(g[1]),[BigInt(g[2]),Number(g[3]),BigInt(g[4]),l(g[5])]]));
 let smallRows=0,smallEdges=0;
 for(const m of small.matchAll(/finish s(\d+) ⟨(\d+),(\d+),(\d+),(\d+),(\d+),\[([\d,]+)\]⟩ \[([^\]]*)\]/g)){
   const id=Number(m[1]),[b,c,D,xs]=states.get(id),[z,H,e,M,r]=m.slice(2,7).map(BigInt),costs=l(m[7]);
   const old={z,H,e,scale:M},st={c,D,b},prices=[r,...costs],twice=2n*3n**BigInt(c+1)*xs.reduce((a,f)=>a*f,1n);
   if(z<44n||H<2n||M<=0n||D>twice||xs.length!==costs.length||new Set(xs).size!==xs.length||!prices.every(n=>2n*M<=n*(H-1n))||!num.budget(c,D,twice/2n,z,H,M,prices))throw Error("SmallForest scalar "+id);
   if(Number(e)!==[7,13,17,19,31,61,89].find(v=>(1n<<BigInt(v))-1n>=z))throw Error("wrong exponent");
   const kids=positive(st,old,xs,prices),wants=[...m[8].matchAll(/s(\d+)/g)].map(n=>states.get(Number(n[1])));
   const serialize=t=>t.map(v=>Array.isArray(v)?v.join(","):String(v)).join("/");
   if(kids.map(serialize).join(";")!==wants.map(serialize).join(";"))throw Error("SmallForest successor "+id);smallRows++;smallEdges+=kids.length;
 }
 if(smallRows!==29||states.size!==34)throw Error("incomplete SmallForest "+smallRows);
 checkpoint.missing=[...missed];checkpoint.extra=[...extra];checkpoint.summary={prime61:stat,small_forest:{rows:smallRows,edges:smallEdges},calls:counter.calls,arithmetic:ar.metrics};return checkpoint;
}

 const start=clocks(),n0=counter.nodes;let stack=checkpoint.stack;
 while(stack.length && counter.nodes-n0<limit && clocks()-start<75000){
   const [st,parent,xx]=stack.pop(),xs=xx.map(BigInt);args=null;const old=reader.step(st,parent);counter.nodes++;
   if(old.terminal){if(BigInt(st.D)<2n*3n**BigInt(st.c+1)*xs.reduce((a,b)=>a*b,1n))throw Error("terminal mismatch");counter.terminal++;continue}
   const {b,H,scale,mode,literal,twice}=args,D=BigInt(st.D),tag=rank.get(reader.index-1);let z,prices;
   if(tag!==undefined){z=tag===0?b+1n:tag===1?H:tag===2?BigInt(parent):num.ranks(b,st.c,H,xs,tag-2)[tag-2];prices=num.prices(xs,st.c,z,H,scale,mode,literal);}
   else {
     if(st.c||literal)throw Error("literal omission"); const choices=num.rankStream(b,0,H,xs);let found=false;
     for(let j=0;j<=12;j++){const next=choices.next();if(next.done)break;z=next.value;const lower=num.necessary(xs,z,H,scale);if(!num.budget(0,D,twice/2n,z,H,scale,[0n,lower]))continue;
       prices=num.prices(xs,0,z,H,scale,mode,null);if(num.budget(0,D,twice/2n,z,H,scale,prices)){found=true;break;}}
     if(!found){z=b+1n;prices=num.prices(xs,0,z,H,scale,mode,null)}
   }
   const ordered=new Map(st.X.map((v,i)=>[String(v),i]));
   const oldPrices=[BigInt(old.rate),...xs.map(f=>BigInt(old.costs[ordered.get(String(f))]))];
   if(z!==BigInt(old.z)||String(prices)!==String(oldPrices))throw Error("predicted price/cutoff mismatch at "+counter.nodes);
   if(!num.budget(st.c,D,twice/2n,z,H,scale,prices))throw Error("strict rational budget");
   let children;
   if(st.c){children=positive(st,old,xs,prices);counter.positive++}
   else{const err=ar.price(b,D,xs,z,H,scale,prices.slice(1));if(err)throw Error("zero price "+err);children=ar.successor(b,D,xs,z).map(([q,t,ys])=>[q,0,t,ys]);}
   const map=new Map(children.map(k=>[String(k[0]),k]));if(map.size!==old.children.length)throw Error("changed arity");
   for(let i=old.children.length-1;i>=0;i--){const c=old.children[i],v=map.get(String(c.b));
     if(!v||v[1]!==c.c||v[2]!==BigInt(c.D)||String(c.X)!==String([...v[3]].sort((a,b)=>a<b?-1:a>b?1:0)))throw Error("exact child mismatch");stack.push([c,old.z,v[3].map(String)]);}
   counter.edges+=children.length;counter.priced++;
 }
 for(const n of ["congruences","price_inequalities","subsets_visited"]) counter[n]+=ar.metrics[n];
 checkpoint.position=reader.position();checkpoint.missing=[...missed];checkpoint.extra=[...extra];checkpoint.finished=!stack.length;
 if(checkpoint.finished&&(counter.nodes!==369516||counter.priced!==278368||counter.edges!==369515||String(checkpoint.position)!=="727682,46351,278368,-1"))throw Error("incomplete forest");
 return checkpoint;
}
const s={position:null,stack:[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null,["13","19","31","43","47"]]],missing:[],extra:[],counters:{nodes:0,priced:0,positive:0,terminal:0,edges:0,calls:0,congruences:0,price_inequalities:0,subsets_visited:0}};
if(weightedOutput)s.frequency=Object.create(null);
while(!s.finished)compareWhole(load,24000,s);
const child={outer:true,counters:{calls:0},missing:[],extra:[]};if(weightedOutput)child.frequency=Object.create(null);
const outer=compareWhole(load,0,child);
fs.writeFileSync(output,JSON.stringify({mixed:s.counters,original_end:s.position,outer:outer.summary,outer_classifications:outer.counters},null,2)+"\n");

if(weightedOutput){
  const counts=new Map(Object.entries(s.frequency));
  for(const [key,value] of Object.entries(outer.frequency)){
    const previous=counts.get(key);
    if(previous!==undefined&&(previous%2)!==(value%2))throw Error("Boolean changed between subtrees");
    counts.set(key,previous===undefined?value:previous+value-value%2);
  }
  if(counts.size!==62951)throw Error("incomplete weighted query set");
  const bytes=[];const put=n=>{while(n>=128n){bytes.push(128+Number(n%128n));n/=128n;}bytes.push(Number(n));};
  let prev=0n;for(const [q,n] of [...counts].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)){put(BigInt(q)-prev);put(BigInt(n));prev=BigInt(q);}
  const data=Buffer.from(bytes).toString("base64");
  if(crypto.createHash("sha256").update(data).digest("hex")!=="54ebafd8587ca97116a4f2de14472278d67b2bdcc6302f164024e36138c70a25")throw Error("weighted query reconstruction differs");
  fs.writeFileSync(weightedOutput,data+"\n");
}
