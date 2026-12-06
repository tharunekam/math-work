import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {join} from "node:path";

// Original W110 fourth-level proofs. All public source identities are fixed.
const bindings={
  "repository": "tharunekam/open-math-agents",
  "commit": "ef410961f6459cfd6e96d432b01d75a29b86fe0a",
  "files": [
    {
      "path": "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.lean",
      "sha256": "58ce6ecef7165f13ff9256c2386515f92ae303b93fb816e1b68cfde7db74c247",
      "gitBlob": "85e49e568e54eb193d49ffe2cb77d900190603ea"
    },
    {
      "path": "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.lean",
      "sha256": "1568425b3909ac1f143e5f0b77762cd8d76b9b23f95299629bfabf58bc8991bd",
      "gitBlob": "ccfb7238f765cc6f367d0f1c2a57a55a45750d8f"
    },
    {
      "path": "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.lean",
      "sha256": "bbe928747c57fe3cf5b59e784559a4e7f093f56230a7de39684a2b0b67a76693",
      "gitBlob": "399a87a7ac10fe11f5ef56341f7634fda8808ccb"
    },
    {
      "path": "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H4.lean",
      "sha256": "01022def8c9b2fd94dd94e7982d1789b13b5c47939714845567e216007031b2c",
      "gitBlob": "e8ed89dd10b74c1bbed840a75b3b5f5674d58ad4"
    }
  ],
  "graphSHA256": "680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b",
  "supportSHA256": "aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d"
};

function extract(sources){
 const checked=(t,m)=>{if(!t)throw Error(m)}, nums=(s)=>s.split(",").map(Number), rows=s=>[...s.matchAll(/!\[(-?\d+(?:,-?\d+)*)\]/g)].map(m=>nums(m[1]));
 const overall=[],routes=[];
 for(let fi=0;fi<sources.length;fi++){
   const l=sources[fi].split("\n"),get=p=>{const h=l.find(x=>x.startsWith(p));checked(h,p);return h};
   const base=rows(get("def base : Fin 38")),lo=rows(get("def low : Fin 5")),hi=rows(get("def high : Fin 5"));checked(base.length===38&&lo.length===5&&hi.length===5,"root definitions");
   const context={},split={},solve={},ancestry={};let cg=null,leaf=null,mode="";
   for(const ln of l){
     let m=ln.match(/^namespace W22Vega13\.C(\d\d)(?:\.N(\d+))?$/);if(m){cg=+m[1];mode=m[2]?"leaf":"context";leaf=m[2]?{cell:cg,node:+m[2],file:fi+1}:null;continue}
     if(ln.startsWith("end W22Vega13.C")&&cg!==null){if(mode==="leaf"){checked(leaf.pairs&&leaf.squares&&leaf.nPol>0&&leaf.scale&&leaf.bound&&leaf.r,`incomplete C${cg} N${leaf.node}`);overall.push(leaf)}cg=null;mode="";continue}
     if(cg===null)continue;
     if(mode==="context"){
       const key=id=>cg+"-"+id;
       if(m=ln.match(/^def t0 := roots (\d+) (true|false)$/)){checked(cg===+m[1],"cell roots");const bits=[4,3,2,1,0].map(i=>(cg>>i)&1);context[key(0)]=[...base,...bits.map((x,i)=>x?hi[i]:lo[i]),...(m[2]==="true"?lo.filter((r,i)=>bits[i]).map(r=>r.map(x=>-x)):[])];continue}
       if(m=ln.match(/^def l(\d+) : Linear 13 := !\[([-\d,]+)\]$/)){split[key(+m[1])]=nums(m[2]);continue}
       if(m=ln.match(/^def t(\d+) := AffineClosure\.(positive|negative) t(\d+) l(\d+)$/)){const [dest,from,form]=[m[1],m[3],m[4]].map(Number);let ctx=context[key(from)],v=split[key(form)];checked(ctx&&v&&from===form,"parent split");ancestry[key(dest)]=[from,m[2]];if(m[2]==="negative")v=v.map(x=>-x);context[key(dest)]=ctx.slice(38).some(u=>String(u)===String(v))?ctx:ctx.concat([v]);continue}
       if(m=ln.match(/^theorem solve(\d+) : .*? := (?:AffineWireTree\.combine t(\d+) l(\d+) goal solve(\d+) solve(\d+)|N(\d+)\.conclusion)$/)){let n=+m[1];if(m[6]){checked(n===+m[6],"join uses other leaf");solve[key(n)]={leaf:n}}else{checked(+m[2]===n&&+m[3]===n,"join uses another form");checked(String(ancestry[key(+m[4])])===String([n,"positive"])&&String(ancestry[key(+m[5])])===String([n,"negative"]),"split children have wrong contexts");solve[key(n)]={children:[+m[4],+m[5]]}}}
     }
     if(mode==="leaf"){
       if(m=ln.match(/^abbrev f := form t(\d+)$/)){checked(+m[1]===leaf.node,"wrong leaf context");leaf.r=context[cg+"-"+leaf.node];checked(leaf.r,"original leaf context missing");continue}
       if(m=ln.match(/^def p : Fin (\d+) → CachedRows\.Data := !\[(.*)\]$/)){leaf.nPol=+m[1];checked([...m[2].matchAll(/⟨/g)].length===leaf.nPol,"policy count");continue}
       if(m=ln.match(/^def pts : List \(ProductTerm t(\d+)\.length\) := \[(.*)\]$/)){checked(+m[1]===leaf.node,"wrong pts context");let a=[...m[2].matchAll(/\((0x[0-9a-f]+|\d+),(\d+),(\d+)\)/g)];checked(a.map(t=>t[0]).join(",")===m[2],"unparsed product literals");leaf.pairs=a.map(t=>{let u=+t[2],v=+t[3];checked(BigInt(t[1])>0n&&u>=0&&v>=u&&v<leaf.r.length,"invalid positive product");return [u,v]});continue}
       if(m=ln.match(/^def sqs : List \(SquareTerm 13\) := \[(.*)\]$/)){let a=[...m[1].matchAll(/\((0x[0-9a-f]+|\d+),!\[([-\d,]+)\]\)/g)];checked(a.map(t=>t[0]).join(",")===m[1],"unparsed square literals");leaf.squares=a.map(t=>{let u=nums(t[2]);checked(u.length===13&&BigInt(t[1])>0n,"invalid positive square");return u});continue}
       if(m=ln.match(/^def scale : ℕ := (0x[0-9a-f]+|\d+)$/))leaf.scale=BigInt(m[1])>0n;
       if(ln.includes("exact sound graph width scale f p pts sqs pos caps bound energy"))leaf.bound=true;
     }
   }
   for(const m of sources[fi].matchAll(/exact CanonicalCaseTable.transfer (\d+) (true|false) C(\d\d)\.solve0/g)){
     const cell=+m[1];checked(cell===+m[3],"wrong transfer");const leaves=[],visited=new Set();function walk(n){checked(!visited.has(n),"duplicate leaf or join");visited.add(n);const x=solve[cell+"-"+n];checked(x,"unresolved join "+cell+"-"+n);if(x.children)x.children.forEach(walk);else leaves.push(n)}walk(0);
     const literals=overall.filter(n=>n.file===fi+1&&n.cell===cell).map(n=>n.node);checked(String(leaves.slice().sort())===String(literals.slice().sort()),"leaf topology mismatch");routes.push({file:fi+1,cell,leaves});
   }
 }
 const actual=overall.map(o=>o.cell+"-"+o.node);checked(new Set(actual).size===actual.length,"repeated leaf");return{leaves:overall,routes};
}

function residuals(leaf,source,g){
 const id="C"+String(leaf.cell).padStart(2,"0")+".N"+leaf.node,mark="namespace W22Vega13."+id+"\n",s=source.split(mark)[1].split("\nend W22Vega13."+id)[0].split("\n"),find=p=>s.find(l=>l.startsWith(p)),check=(t,msg)=>{if(!t)throw Error(id+": "+msg)};
 const a=Array.from({length:13},(_,j)=>j),sc=BigInt(find("def scale : ℕ := ").split(" := ")[1]),R=leaf.r.map(row=>row.map(BigInt)),q=Array.from({length:13},()=>Array(13).fill(0n));let number=0,rawRows=0,diagRows=0,weightTotal=0n;
 const full=find("def p : Fin "),ps=full.split(":= ![")[1].slice(0,-1),pol=[...ps.matchAll(/⟨(0x[0-9a-f]+|\d+),(0x[0-9a-f]+|\d+),(0x[0-9a-f]+|\d+),\[(.*?)\]⟩/g)];check(pol.map(x=>x[0]).join(",")===ps&&pol.length===leaf.nPol,"all policies parsed");
 for(const m of pol){
   const D=BigInt(m[1]),w=BigInt(m[2]),tag=BigInt(m[3]),mix=w*sc/(D*D);check(D>0n&&mix>0n,"positive weights");weightTotal+=mix*D*D;
   const input=m[4],rs=[...input.matchAll(/\.raw (\d+) (0x[0-9a-f]+|\d+) (\d+) (0x[0-9a-f]+|\d+)|\.diag (0x[0-9a-f]+|\d+)/g)];check(rs.map(x=>x[0]).join(",")===input,"all rows parsed");
   const M=a.map(i=>{const t=Number((tag>>BigInt(4*i))&15n),e=rs[t-2];if(t<=1||e?.[5]){const d=t===0?0n:t===1?D:BigInt(e[5]);check(0n<=d&&d<=D,"diagonal capacity");diagRows++;return a.map(j=>j===i?d:0n)}check(e&&e[1],"raw tag");const b=BigInt(e[1]),v=BigInt(e[2]),mask=(1n<<b)-1n,c=1n<<(b-1n);const u=a.map(j=>((v>>(b*BigInt(j)))&mask)-c);
       const len=Number(e[3]),payload=BigInt(e[4]);let cursor=0;
       function readU(){let n=0n,shift=0n;for(;;){check(cursor<len,"truncated capacity");const t=(payload>>BigInt(8*cursor++))&255n;n+=(t&127n)<<shift;if(t<128n)return n;shift+=7n}}
       function implication(target){const code=readU(),den=(code%2n)?readU():1n,count=Number(code/2n);check(den>0n&&count<=len,"wrong implication denominator/length");const residual=target.map(v=>den*v);for(let t=0;t<count;t++){const rr=Number(readU()),mult=readU();check(rr<R.length&&mult>0n,"incorrect capacity term");for(const j of a)residual[j]-=mult*R[rr][j]}check(residual.every(v=>v>=0n),"raw capacity coefficient violation")}
       implication(u);implication(a.map(j=>(j===i?D:0n)-u[j]));check(cursor===len,"unconsumed original capacity bytes");rawRows++;return u});
   check(a.every(j=>M.reduce((acc,row)=>acc+row[j],0n)*2n===D),"half column identities");
   const edgeM=a.map(i=>a.map(j=>a.reduce((s,k)=>s+(((g[i]>>k)&1)?M[k][j]:0n),0n)));for(const i of a)for(const j of a){let v=0n;for(const k of a)v+=M[k][i]*edgeM[k][j];q[i][j]+=mix*(D*D-25n*v)}
 }
 function remove(c,u,v){const d=c*sc;for(const i of a)for(const j of a)q[i][j]-=d*u[i]*v[j]}
 for(const m of find("def pts : List ").matchAll(/\((0x[0-9a-f]+|\d+),(\d+),(\d+)\)/g))remove(BigInt(m[1]),R[+m[2]],R[+m[3]]);
 for(const m of find("def sqs : List ").matchAll(/\((0x[0-9a-f]+|\d+),!\[([-\d,]+)\]\)/g)){const r=m[2].split(",").map(BigInt);remove(BigInt(m[1]),r,r)}
 const res=[];let min=null,max=0n,scaledLower=null;for(const i of a)for(let j=i;j<13;j++){const v=q[i][j]+(i===j?0n:q[j][i]);check(v>=0n,"negative actual residual on "+[i,j]+" = "+v);if(v>0n)res.push([i,j]);if(min===null||v<min)min=v;if(v>max)max=v;const d=(i===j?2n:1n)*v;if(scaledLower===null||d<scaledLower)scaledLower=d;number++}return{residual:res,rawRows,diagRows,mixDenominator:weightTotal.toString(),coefficients:number,max:max.toString(),min:min.toString(),twiceHomogeneousFloor:scaledLower.toString()}
}

function eliminate(rows,products,squares,support,required){
 const I=Array.from({length:13},(_,i)=>i).filter(i=>(support>>i)&1),pos=I.flatMap((v,j)=>(required>>v)&1?[j]:[]),numRows=rows.length;
 const V=[...rows,...squares].map(r=>I.map(i=>BigInt(r[i]))),z=new Set(squares.map((v,i)=>numRows+i));for(const [i,j] of products)if(i===j)z.add(i);
 const abs=q=>q<0n?-q:q;function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a}function prim(v){let d=0n;for(const x of v){d=gcd(d,x);if(d===1n)break}return d>1n?v.map(x=>x/d):v}
 function rem(r,b){let h=r;for(const [i,s] of b)if(h[i]!==0n){let a=s[i],v=h[i];h=prim(h.map((e,j)=>e*a-v*s[j]))}return h}
 function basis(indices){let b=[];for(const i of [...indices].sort((x,y)=>x-y)){let h=rem(V[i],b),p=h.findIndex(x=>x!==0n);if(p<0)continue;if(h[p]<0n)h=h.map(x=>-x);b.push([p,h]);b.sort((u,v)=>u[0]-v[0])}return b}
 const memo=new Map();let calls=0,branch=0;
 function solve(zero){++calls;let key=[...zero].sort((a,b)=>a-b).join(",");if(memo.has(key))return memo.get(key);
 function proof(){let b=basis(zero),signs=V.map(v=>{let r=rem(v,b);if(r.every(x=>x===0n))return 0;if(r.every(x=>x>=0n)&&pos.some(i=>r[i]>0n))return 1;if(r.every(x=>x<=0n)&&pos.some(i=>r[i]<0n))return -1;return 2});
 if(signs.slice(0,numRows).includes(-1)||pos.some(k=>signs[I[k]]===0))return true;
 let add=new Set(),next;for(const [i,j] of products){let a=signs[i],c=signs[j];if(a===0||c===0)continue;if(a===1&&c===1)return true;if(a===1)add.add(j);else if(c===1)add.add(i);else if(next===undefined)next=[i,j]}
 if([...add].some(i=>!zero.has(i)))return solve(new Set([...zero,...add]));if(!next)return false;branch++;return solve(new Set([...zero,next[0]]))&&solve(new Set([...zero,next[1]]))}
 let a=proof();memo.set(key,a);return a
 }
 let y=solve(z);return{excluded:y,calls,branch}
}

function replayAll(sources,graph,document){
 const ok=(x,m)=>{if(!x)throw Error(m)},population=n=>n.toString(2).replaceAll("0","").length;
 const G=[...graph.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(m=>Number(m[2])),masks=document.maps.map(e=>e.support),minimal=masks.filter(m=>population(m)===9),supersets=Array.from({length:8192},(_,k)=>k).filter(m=>minimal.some(f=>(f&m)===f));
 ok(minimal.length===19&&masks.length===120&&String(masks)===String(supersets),"incomplete residual support antichain");
 const {leaves,routes}=extract(sources),cells=routes.map(v=>v.cell).sort((a,b)=>a-b),a=Array.from({length:13},(_,j)=>j);
 const crownAssignments=[],crownCode=sources[0].split("namespace W22Vega13.CrownDispatch\n")[1].split("\nend W22Vega13.CrownDispatch")[0];
 const defs=[...crownCode.matchAll(/^  \| (\d+) => \((\d+),\[(.*?)\]\)$/gm)].map(t=>({idx:+t[1],den:+t[2],terms:[...t[3].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]])}));
 for(const src of sources){const graphTables=[...src.matchAll(/^def masks : Fin 13 → ℕ := !\[([\d, ]+)\]$/gm)];ok(graphTables.length>=1&&graphTables.every(z=>String(z[1].split(",").map(Number))===String(G)),"original adjacency mismatch");ok(!src.includes("exact CrownDispatch.eight")||src.includes(crownCode),"crown source block mismatch")}
 const cr=[...crownCode.split("def route : Fin 8 → ℕ × ℕ × ℕ := ![")[1].split("]\n")[0].matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(t=>[+t[1],+t[2],+t[3]]);
 const rows=(s,p)=>[...s.split("\n").find(x=>x.startsWith(p)).matchAll(/!\[(-?\d+(?:,-?\d+)*)\]/g)].map(m=>m[1].split(",").map(Number));
 const base=rows(sources[0],"def base : Fin 38"),low=rows(sources[0],"def low : Fin 5"),high=rows(sources[0],"def high : Fin 5");ok(base.length===38&&low.length===5&&high.length===5,"root shapes");
 for(let file=0;file<sources.length;file++){
   const src=sources[file],table=src.split("namespace W22Vega13.Dispatch"+(file+1)+"\n")[1].split("\nend W22Vega13.Dispatch"+(file+1))[0];
   const each=table.split("\n").filter(l=>l.startsWith("  · "));ok(each.length===32,"original routing table length");
   for(let n=0;n<32;n++){let text=each[n],m; if(m=text.match(/exact CrownDispatch\.eight (\d+) /)){const [cell,r0,r1]=cr[+m[1]];ok(cell===n,"crown assigned to wrong cell");crownAssignments.push(cell);
     const bits=[4,3,2,1,0].map(i=>(cell>>i)&1),R=[...base,...bits.map((b,i)=>b?high[i]:low[i]),...low.filter((v,i)=>bits[i]).map(v=>v.map(x=>-x))];for(const [r,wanted] of [[r0,a.map(i=>50*((296>>i)&1)-11)],[r1,a.map(i=>2*((316>>i)&1)-1)]]){const d=defs[r];ok(d.idx===r&&d.den>0,"crown denominator");for(let i=0;i<13;i++){const lhs=d.terms.reduce((s,[mult,t])=>s+mult*R[t][i],0);ok(lhs<=d.den*wanted[i],"invalid crown implication")}}
   }else if(m=text.match(/exact CanonicalCaseTable\.transfer (\d+) (?:true|false) C(\d\d)\.solve0/)){ok(+m[1]===n&&+m[2]===n&&routes.some(r=>r.file===file+1&&r.cell===n),"original numerical dispatch")}else ok(text.includes("False.elim"),"unparsed original dispatch entry")}
 }
 ok(a.flatMap(i=>a.filter(j=>i<j&&((316>>i)&1)&&((316>>j)&1)&&((G[i]>>j)&1)).map(j=>[i,j].join("-"))).join(",")==="2-4","wrong original crown geometry");
 ok(cells.length===24&&crownAssignments.length===8&&new Set([...cells,...crownAssignments]).size===32,"incorrect 32-cell topology");
 const perLeaf=[],sum={numericalCells:cells.length,crownCells:crownAssignments.length,leaves:0,policies:0,rawCapacityRows:0,diagonalCapacityRows:0,halfMassColumns:0,energyCoefficients:0,implicitPositiveMonomials:0,products:0,squares:0,mandatoryTests:0,mandatoryViaResidual:0,mandatoryViaGeneratorElimination:0,exactSupportTests:0,unresolved:0};
 for(const t of leaves){
   const r=residuals(t,sources[t.file-1],G),strict=(m)=>r.residual.some(([i,j])=>((m>>i)&1)&&((m>>j)&1)),proved=new Set();let direct=0,branch=0,operations=0;
   for(const m of minimal){if(strict(m)){direct++;proved.add(m);continue}const proof=eliminate(t.r,t.pairs,t.squares,8191,m);ok(proof.excluded,"unresolved original domain "+[t.cell,t.node,m]);proved.add(m);branch+=proof.branch;operations+=proof.calls}
   let amount=0;for(const m of masks){ok(minimal.some(f=>(f&m)===f&&proved.has(f)),"missing support from antichain");if(!strict(m))ok(eliminate(t.r,t.pairs,t.squares,m,m).excluded,"unresolved direct exact support "+[t.cell,t.node,m]);amount++}
   const row={cell:t.cell,node:t.node,policies:t.nPol,products:t.pairs.length,squares:t.squares.length,implicitPositiveMonomials:r.residual.length,twiceUniformResidualFloor:r.twiceHomogeneousFloor,originalMixtureWeight:r.mixDenominator,mandatoryCoresByResidual:direct,mandatoryCoresByElimination:minimal.length-direct,eliminationCalls:operations,binaryEqualitySplits:branch,coveredExactSupports:amount};perLeaf.push(row);
   sum.leaves++;sum.policies+=t.nPol;sum.rawCapacityRows+=r.rawRows;sum.diagonalCapacityRows+=r.diagRows;sum.halfMassColumns+=13*t.nPol;sum.energyCoefficients+=r.coefficients;sum.implicitPositiveMonomials+=r.residual.length;sum.products+=t.pairs.length;sum.squares+=t.squares.length;sum.mandatoryTests+=minimal.length;sum.mandatoryViaResidual+=direct;sum.mandatoryViaGeneratorElimination+=minimal.length-direct;sum.exactSupportTests+=amount;
 }
 const exceptional=perLeaf.find(x=>x.cell===20&&x.node===1);ok(exceptional.twiceUniformResidualFloor==="52"&&exceptional.originalMixtureWeight==="2048","wrong C20.N1 physical strict margin");
 return {normalizedGraph:"original 13 physical vertices, unordered energy",forbiddenMinimalSupports:minimal,residualSupportCount:masks.length,numericCells:cells,crownCells:crownAssignments.sort((a,b)=>a-b),summary:sum,exceptionalC20N1:{additionalMinimumResidual:"26 times squared total mass",originalMixtureWeight:"2048",unorderedThresholdGap:"13/51200",uniformUnorderedUpperBound:"1011/51200"},perLeaf:perLeaf.sort((a,b)=>a.cell-b.cell||a.node-b.node)};
}

function checked(raw,expected){const digest=createHash("sha256").update(raw).digest("hex");if(digest!==expected)throw Error("source digest mismatch "+expected);return raw.toString("utf8")}
const arg=process.argv.slice(2);if(arg.length!==2||!["--git","--files"].includes(arg[0]))throw Error("use: node check_original_heavy.mjs --git /path/to/open-math-agents (or --files /path/to/root/containing/proofs)");
const sources=bindings.files.map(({path,sha256})=>checked(arg[0]==="--files"?readFileSync(join(arg[1],path)):execFileSync("git",["-C",arg[1],"show",bindings.commit+":"+path],{maxBuffer:2000000}),sha256));
const graph=checked(readFileSync(new URL("../c00-sharpness/C00PrimitiveGuard.lean",import.meta.url)),bindings.graphSHA256);
const census=JSON.parse(checked(readFileSync(new URL("../vega-uniform/cycle-envelope/five-cycle-homomorphisms/six-positive-templates.json",import.meta.url)),bindings.supportSHA256));
console.log(JSON.stringify({bindings,...replayAll(sources,graph,census)},null,2));
