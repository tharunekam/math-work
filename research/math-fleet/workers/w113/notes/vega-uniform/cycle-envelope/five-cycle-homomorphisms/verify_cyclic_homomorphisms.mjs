import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function verify(rows,C) {
  const V=rows.map((_,i)=>i), N=1<<V.length, bit=(s,i)=>(s>>i)&1;
  const pop=s=>s?1+pop(s&(s-1)):0, subset=(a,b)=>(a&b)===a;
  const unique=xs=>new Set(xs).size===xs.length;
  const ok=(i,j)=>Math.abs(i-j)===1||Math.abs(i-j)===4;
  if(V.length!==13||C.maximal.length!==56||C.minimalObstructions.length!==80||
     !unique(C.maximal.map(x=>x.support))||!unique(C.minimalObstructions.map(x=>x.support)))throw Error('Bad support registry');
  for(const x of C.maximal){
    if(x.labels.length!==13||x.labels.some((c,i)=>bit(x.support,i)?!Number.isInteger(c)||c<0||c>=5:c!==-1))throw Error('Invalid map coordinates');
    for(const i of V)for(const j of V)if(bit(x.support,i)&&bit(x.support,j)&&bit(rows[i],j)&&!ok(x.labels[i],x.labels[j]))throw Error('Unpreserved edge');
  }
  const types=new Map(C.obstructionTypes.map(t=>[t.code,t]));
  if(types.size!==4)throw Error('Expected four obstruction types');
  let trials=0;
  for(const [,t] of types){
    const A=t.canonicalAdjacency;
    if(A.length!==8||A.some((row,i)=>bit(row,i)||A.some((col,j)=>bit(row,j)!==bit(col,i))))throw Error('Invalid obstruction matrix');
    let firstValid=null;
    for(let word=0;word<5**7;word++){
      let n=word;const c=[0];for(let j=1;j<8;j++){c.push(n%5);n=Math.floor(n/5);}
      trials++;
      if(A.every((row,i)=>A.every((_,j)=>!bit(row,j)||ok(c[i],c[j])))){firstValid=c;break;}
    }
    if(firstValid!==null)throw Error('Obstruction mapped to the five-cycle '+t.code);
  }
  for(const x of C.minimalObstructions){
    const t=types.get(x.code);
    if(!t||x.order.length!==8||!unique(x.order)||x.order.reduce((m,i)=>m|(1<<i),0)!==x.support)throw Error('Invalid isomorphism');
    for(let i=0;i<8;i++)for(let j=0;j<8;j++)
      if(bit(rows[x.order[i]],x.order[j])!==bit(t.canonicalAdjacency[i],j))throw Error('Obstruction edges mismatch');
  }
  const yes=[],no=[];
  for(let s=0;s<N;s++){
    const covered=C.maximal.some(x=>subset(s,x.support)), obstructed=C.minimalObstructions.some(x=>subset(x.support,s));
    if(covered===obstructed)throw Error('Undecided/conflicting support '+s);
    (covered?yes:no).push(s);
  }
  const yesSet=new Set(yes),noSet=new Set(no);
  const mx=yes.filter(s=>V.every(i=>bit(s,i)||!yesSet.has(s|(1<<i))));
  const mn=no.filter(s=>V.every(i=>!bit(s,i)||!noSet.has(s^(1<<i))));
  if(mx.length!==C.maximal.length||mx.some(s=>!C.maximal.some(x=>x.support===s)))throw Error('Nonmaximal list');
  if(mn.length!==C.minimalObstructions.length||mn.some(s=>!C.minimalObstructions.some(x=>x.support===s)))throw Error('Nonminimal list');
  if(yes.length!==7638||no.length!==554||trials!==312500)throw Error('Wrong census');
  const sizeCounts=arr=>arr.reduce((a,s)=>(a[pop(s)]=(a[pop(s)]||0)+1,a),{});
  if(JSON.stringify(sizeCounts(yes))!==JSON.stringify(C.main.homomorphicBySize))throw Error('Size-count mismatch');
  return {positive:yes.length,negative:no.length,maximal:mx.length,minimal:mn.length,types:types.size,exhaustiveNormalizedMaps:trials};
}
const raw=readFileSync(process.argv[2],"utf8"), cert=JSON.parse(readFileSync(process.argv[3],"utf8"));
if(createHash("sha256").update(raw).digest("hex")!==cert.graph_guard_sha256)throw Error("Original graph digest mismatch");
const row=raw.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const masks=[...row.matchAll(/\| \d+ => (\d+)/g)].map(m=>+m[1]);
console.log(JSON.stringify(verify(masks,cert)));
