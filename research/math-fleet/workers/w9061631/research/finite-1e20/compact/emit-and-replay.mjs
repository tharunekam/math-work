import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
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

function buildCompactRoute(rows,nfront){
 const byQ=new Map(),hist=new Map(),C=278460;
 function inv(a,m){let u=a,v=m,x=1,y=0;while(v){const k=Math.floor(u/v);[u,v]=[v,u%v];[x,y]=[y,x-k*y]}if(u!==1)throw Error("nonunit r");return (x%m+m)%m}
 for(const [k,r,s,t] of rows){const q=5*r*s*t-1;let g=byQ.get(q);if(!g){g={q,count:0,values:new Map(),res:new Set()};byQ.set(q,g)}g.count++;g.values.set(r,(g.values.get(r)||0)+1);const n=(C*(k%q)+1)%q;if((r*n+s)%q!==0)throw Error("bad row");g.res.add(n)}
 const groups=[...byQ.values()].sort((a,b)=>b.count-a.count||a.q-b.q).map((z,i)=>({q:z.q,id:i+1,res:[...z.res].sort((a,b)=>a-b),r:[...z.values].sort((a,b)=>b[1]-a[1]||a[0]-b[0]).map(a=>a[0])}));
 const ids=new Map(groups.map(g=>[g.q,g.id]));
 const front=groups.slice(0,nfront).map(g=>{const vals=new Uint8Array(g.q);for(const n of g.res)vals[n]=1;return {...g,vals}});
 const pending=[],rest=new Map();let frontHit=0,tries=0,maxTrials=0,tableHits=0;
 for(const [k,r,s,t] of rows){let route=null;for(const g of front)if(g.vals[(C*(k%g.q)+1)%g.q]){route=g;break}
   if(route)frontHit++;else{const q=5*r*s*t-1,ident=ids.get(q);pending.push([k,ident,1,1]);route=groups[ident-1]}
   const q=route.q,h=(q+1)/5,n=(C*(k%q)+1)%q;let tried=0,found;
   for(const a of route.r){tried++;const b=(q-(a*n)%q)%q;if(!b||h%(a*b)!==0)continue;const v=h/(a*b);
     if(108*5*b*b*v>(q-108)*2241206)continue;
     found=[a,b,v];break;
   }if(!found)throw Error("not recoverable");tries+=tried;maxTrials=Math.max(maxTrials,tried);const N=BigInt(k)*278460n+1n,[A,B,T]=found.map(BigInt),Q=BigInt(q),V=(A*N+B)/Q,X=B*T*V,D=5n*X-N;
   if(Q*V!==A*N+B||D<=0n||3n*X>N||108n*D>N||X%V||X%B||(V+B)%D)throw Error("reconstructed weighted witness failed");
 }
 const hashed=buildIndex(pending),slots=hashed.slots.map(id=>hashed.palette[id][0]);
 return {groups:groups.map(g=>({q:g.q,r:g.r})),front:front.map(g=>({id:g.id,q:g.q,mask:g.res.reduce((v,n)=>v|(1n<<BigInt(n)),0n).toString(16)})),H:hashed.H,P:hashed.P,disps:hashed.disps,slots,db:hashed.dispBits,sb:Math.ceil(Math.log2(groups.length+1)),stats:{total:rows.length,fallback:pending.length,frontHit,tries,maxTrials,allModuli:groups.length,rootChoices:groups.reduce((s,g)=>s+g.r.length,0),maxD:hashed.maxD}};
}

function emitCompact(big,route){
 const opt='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 60000000 in\n';
 function pack(xs,w){let parts=[];for(let i=0;i<xs.length;i+=32){let v=0n;for(let j=Math.min(xs.length-1,i+31);j>=i;j--)v=(v<<BigInt(w))+BigInt(xs[j]);parts.push('0x'+v.toString(16))}return '#['+parts.join(',')+']'}
 const lib=[];
 lib.push(opt+'private def routes : Array (ℕ × List ℕ) := #[(0,[])'+route.groups.map(g=>',('+g.q+',['+g.r.join(',')+'])').join('')+']');
 lib.push(opt+'private def front : List (ℕ × ℕ × ℕ) := ['+route.front.map(x=>'('+x.q+',0x'+x.mask+','+x.id+')').join(',')+']');
 lib.push(opt+'private def displacements : Array ℕ := '+pack(route.disps,route.db));
 lib.push(opt+'private def routeIds : Array ℕ := '+pack(route.slots,route.sb));
 lib.push('private def frontId (n : ℕ) : List (ℕ × ℕ × ℕ) → ℕ\n  | [] => 0\n  | (q,mask,id)::rest => if mask.testBit (n%q) then id else frontId n rest');
 lib.push('private def recover (q h residue : ℕ) : List ℕ → Witness\n  | [] => ⟨0,0,0⟩\n  | r::rest =>\n    let s := (q-(r*residue)%q)%q\n    let t := h/(r*s)\n    if 0<s ∧ (r*s)∣h ∧ 108*(5*s^2*t)≤(q-108)*2241206 then ⟨r,s,t⟩\n    else recover q h residue rest');
 lib.push('def chosen (n : ℕ) : Witness :=\n  let k := n/278460\n  let primary := frontId n front\n  let id := if primary=0 then\n      let d := unpack displacements '+route.db+' (k%'+route.H+')\n      let j := (k%'+route.P+'+d*(1+k/'+route.H+'%'+(route.P-1)+'))%'+route.P+'\n      unpack routeIds '+route.sb+' j\n    else primary\n  let p := (routes[id]?).getD (0,[])\n  recover p.1 ((p.1+1)/5) (n%p.1) p.2');
 const a=big.indexOf(opt+'private def offsets'),b=big.indexOf('def ws19 :',a);
 if(a<0||b<=a)throw Error("old source boundary absent");
 return big.slice(0,a)+lib.join('\n\n')+'\n\n'+big.slice(b);
}

function replayLiteral(source, rows) {
 const field=(name)=>source.split("\n").find(l=>l.startsWith('private def '+name+' :'));
 const coefficients=[...field('routes').matchAll(/\((\d+),\[([0-9,]*)\]\)/g)].map(m=>[Number(m[1]),m[2]?m[2].split(',').map(Number):[]]);
 const front=[...field('front').matchAll(/\((\d+),(0x[0-9a-f]+),(\d+)\)/g)].map(m=>[Number(m[1]),BigInt(m[2]),Number(m[3])]);
 const packed=name=>[...field(name).matchAll(/0x[0-9a-f]+/g)].map(x=>BigInt(x[0]));const disp=packed('displacements'),slots=packed('routeIds');
 const tab=source.match(/unpack displacements (\d+) \(k%(\d+)\)[\s\S]*?let j := \(k%(\d+)\+d\*\(1\+k\/(\d+)%(\d+)\)\)%(\d+)[\s\S]*?unpack routeIds (\d+) j/);if(!tab)throw Error("missing Lean decoder constants");const [dw,H,P,h2,p1,p2,sw]=tab.slice(1).map(Number);if(h2!==H||p2!==P||p1+1!==P)throw Error("inconsistent perfect hash");
 const unpack=(arr,bits,x)=>Number((arr[Math.floor(x/32)]>>BigInt((x%32)*bits))&((1n<<BigInt(bits))-1n));
 let covered=0,sparse=0,alternatives=0,rt=0,maxTrials=0;
 for(const [k,r,s,t] of rows){
   const n=278460n*BigInt(k)+1n;let id=0;
   for(const [q,mask,route] of front){if((mask>>(n%BigInt(q)))&1n){id=route;break}}
   if(!id){const d=unpack(disp,dw,k%H),j=(k%P+d*(1+Math.floor(k/H)%(P-1)))%P;id=unpack(slots,sw,j);sparse++;}else covered++;
   const [q,roots]=coefficients[id],Q=BigInt(q),h=(Q+1n)/5n;let rec=null,trials=0;
   for(const a of roots){trials++;const A=BigInt(a),B=(Q-(A*(n%Q))%Q)%Q,U=B?h/(A*B):0n;
     if(B&&h%(A*B)===0n&&108n*5n*B*B*U<=(Q-108n)*2241206n){rec=[A,B,U];break}}
   if(!rec)throw Error("source tuple search failed at "+k);rt+=trials;maxTrials=Math.max(maxTrials,trials);
   const [A,B,U]=rec;if(A!==BigInt(r)||B!==BigInt(s)||U!==BigInt(t))alternatives++;
   const v=(A*n+B)/Q,x=B*U*v,o=5n*x-n;
   if(!A||!B||!U||5n*A*B*U!==Q+1n||Q*v!==A*n+B||o<=0n||3n*x>n||108n*o>n||x%B||x%v||(B+v)%o)throw Error("source arithmetic failed at "+k);
 }
 return {hard:rows.length,symbolic:covered,indexed:sparse,frontModuli:front.length,moduli:coefficients.length-1,differentValidTuples:alternatives,rootTrials:rt,maxRootTrials:maxTrials,H,P,dispBits:dw,slotBits:sw};
}
const [folder,prior,out]=process.argv.slice(2),m=JSON.parse(readFileSync(join(folder,"coverage-1e20.json"),"utf8"));const rows=[];
const hash=x=>createHash("sha256").update(x).digest("hex");
for(const f of m.sha256Files){const text=readFileSync(join(folder,f.file),"utf8");if(hash(text)!==f.sha256)throw Error(f.file);rows.push(...text.trim().split("\n").map(JSON.parse))}
const source=readFileSync(prior,"utf8");if(hash(source)!=="22c9b5c942108ae10cebd1c6b97c4e71b145823c61001eac9cfd6d9d5d45844e")throw Error("expected immutable full 10^20 template");
const result=emitCompact(source,buildCompactRoute(rows,50));
if(hash(result)!=="6fba17d8b3b378305f3a9be9c9d692358cdeb1905584a8b486138a99bc010d01"||Buffer.byteLength(result)!==310349)throw Error("wrong generated compact Lean bytes");
writeFileSync(out,result);console.log(JSON.stringify(replayLiteral(result,rows),null,2));
