import {readFileSync,readdirSync} from "node:fs";
import {join,dirname} from "node:path";
import {fileURLToPath} from "node:url";

function matrix(c){const T=BigInt(c.betaTrace),C=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(x=>x.map(BigInt)),K=(a,b)=>[a[0]*b[0]+C*a[1]*b[1],a[0]*b[1]+a[1]*b[0]+T*a[1]*b[1]],k=c.lens.length;
const lenkeys=c.lens.map(x=>x.join(",")),ids=new Map(lenkeys.map((x,i)=>[x,i])),P=c.old.concat(c.profiles.map(r=>r.p)).map(v=>v.map(BigInt)),n=P.length,D=P.map(()=>[]);
function length(a,b){let u=P[a].map((x,i)=>x-P[b][i]),v=u.slice(2),l=K(g[0],K(u,u)),s=K(g[1],K(u,v)),r=K(g[2],K(v,v)),q=[m*(l[0]+2n*s[0]+r[0]),m*(l[1]+2n*s[1]+r[1])].join(",");if(!ids.has(q))ids.set(q,ids.size);return ids.get(q)}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=length(i,j);
let core=Array(k).fill(0);for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){if(D[i][j]>=k)throw Error("uncoded base pair");core[D[i][j]]++}
let base=Array(n);for(let i=9;i<n;i++){base[i]=[];for(let j=0;j<9;j++)base[i].push(D[j][i]);}
return {id:c.id,values:[...ids.keys()],D,core,base,n,k};
}

function packets(c){let n=c.n-9,k=c.k,vals=c.values.length,codeword=(a,w)=>{let t=0n;for(let i=a.length-1;i>=0;i--)t=(t<<BigInt(w))+BigInt(a[i]??0);return t.toString()};let pair=(i,j)=>c.D[Math.min(i,j)][Math.max(i,j)];let pairs=Array.from({length:n+9},(_,i)=>codeword(Array.from({length:n+9},(_,j)=>i===j?0:pair(i,j)),4));let stars=c.base.slice(9).map(z=>Array.from({length:vals},(_,j)=>z.filter(x=>x===j).length));let slots=Array.from({length:Math.ceil(n*(n-1)*(n-2)*(n-3)/24/32)},()=>0n);let checks=0,large=0,rare=0;
for(let l=0;l<n;l++)for(let h=0;h<l;h++)for(let j=0;j<h;j++)for(let i=0;i<j;i++){let r=[i,j,h,l],cs=Array.from({length:vals},(_,j)=>(c.core[j]||0)+r.reduce((t,s)=>t+stars[s][j],0));for(let y=0;y<4;y++)for(let x=0;x<y;x++)cs[pair(9+r[x],9+r[y])]++;if(cs.reduce((t,v)=>t+v,0)!==78)throw Error("bad weight");let occur=cs.map((v,j)=>[j,v]).filter(x=>x[1]>0),v=0;let q;if(occur.length>7){q=occur.filter(x=>x[0]>=k).slice(0,8-k).map(x=>x[0]);if(q.length<8-k)throw Error("insufficient fresh");v=4096;large++;}else{q=occur.filter(x=>x[1]<=13).slice(0,3).map(x=>x[0]);if(q.length!==3)throw Error("counterexample");rare++;}for(let j=0;j<q.length;j++)v+=q[j]<<(4*j);let pos=i+j*(j-1)/2+h*(h-1)*(h-2)/6+l*(l-1)*(l-2)*(l-3)/24;if(pos!==checks)throw Error("not colex");slots[pos>>5]|=BigInt(v)<<BigInt(13*(pos%32));checks++}
return {id:c.id,oldLabels:k,newSites:n,pairs,base:c.core,stars:stars.map(a=>codeword(a,4)),witnesses:slots.map(String),checks,large,rare,labels:c.values.map(s=>s.split(","))};}

function rows(c,q){const A=(xs,f)=>"["+xs.map(f).join(",")+"]",pair=([a,b])=>"("+a+","+b+")",p=([a,b,h,j])=>"(("+a+","+b+"),("+h+","+j+"))",pin=x=>"("+x.join(",")+")",w=s=>"0x"+[...s].reverse().reduce((v,ch)=>(v<<3n)+BigInt(ch),0n).toString(16);
const chart=a=>"⟨"+pin(a.pins)+","+p(a.center)+","+A(a.U,p)+","+A(a.V,p)+"⟩", prof=r=>"⟨"+p(r.p)+","+A(r.old,String)+","+A(r.single,pair)+"⟩",cen=t=>"("+pin(t.slice(0,3))+","+p(t[3])+")";
return "⟨"+[c.betaTrace,c.betaConstant,...c.metric.map(pair),c.distanceMultiplier,w(c.word),A(c.lens,pair),A(c.old,p),A(c.centers,cen),A(c.anchors,chart),A(c.profiles,prof),A(c.missing,pair)].join(",\n   ")+"⟩";}

function printDecision(chunk,number){
 let s="import NineQuartetCensus\n\nnamespace Erdos132.NineQuartetCensus.Page"+number+"\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 80000\n\n";
 for(const d of chunk){const n="row"+d.id;
 s+="def "+n+" : Table :=\n  ⟨"+[d.oldLabels,d.newSites,seq(d.pairs),seq(d.base),seq(d.stars)].join(",")+",\n    "+seq(d.witnesses)+"⟩\n\ntheorem "+n+"_checked : "+n+".checked=true := by decide +kernel\n#print axioms "+n+"_checked\n\n";}
 return s+"end Erdos132.NineQuartetCensus.Page"+number+"\n";
}
function printBinding(models,chunk,number){
 let s="import NineQuartetBindings\n\nnamespace Erdos132.NineQuartetCensus.Binding"+number+"\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
 for(let j=0;j<chunk.length;j++){let t=chunk[j],c=models[j],n=c.id;
 s+="def geometry"+n+" : Erdos132.IntegralAnchor.Datum := "+rows(c,t)+"\n\n";
 s+="def row"+n+" : Table := ⟨"+[t.oldLabels,t.newSites,seq(t.pairs),seq(t.base),seq(t.stars),"[]"].join(",")+"⟩\n\n";
 s+="def labels"+n+" : List Erdos132.IntegralAnchor.Coeff := ["+t.labels.map(x=>"("+x.join(",")+")").join(",")+"]\n\n";
 s+="theorem row"+n+"_checked : (row"+n+".geometryChecked geometry"+n+" labels"+n+" && row"+n+".countsChecked)=true := by decide +kernel\n#print axioms row"+n+"_checked\n\n";}
 return s+"end Erdos132.NineQuartetCensus.Binding"+number+"\n";
}
const tag=v=>BigInt(v)<1000000n?String(BigInt(v)):"0x"+BigInt(v).toString(16);
const seq=a=>"["+a.map(tag).join(",")+"]";
const folder=dirname(fileURLToPath(import.meta.url));
const cases=readdirSync(folder).filter(n=>/^lower-charts-\d\d\.jsonl$/.test(n)).sort().flatMap(name=>readFileSync(join(folder,name),"utf8").trim().split("\n").map(row=>JSON.parse(row).chart));
if(cases.length!==470)throw Error("case inventory length");
const output=cases.map(c=>packets(matrix(c)));
let total=0,large=0,rare=0;
for(let page=0;page<94;page++){
 let number=String(page).padStart(2,"0"),chunk=output.slice(page*5,page*5+5),coords=cases.slice(page*5,page*5+5);
 if(readFileSync(join(folder,"NineQuartetPage"+number+".lean"),"utf8")!==printDecision(chunk,number))throw Error("kernel input changed: decision page "+number);
 if(readFileSync(join(folder,"NineBindingPage"+number+".lean"),"utf8")!==printBinding(coords,chunk,number))throw Error("kernel input changed: geometry page "+number);
 for(let t of chunk){total+=t.checks;large+=t.large;rare+=t.rare}
}
console.log(JSON.stringify({status:"PASS",pages_compared_with_exact_committed_Lean_source:188,charts:470,quartets:total,excess_colours:large,three_rare_witnesses:rare},null,2))
