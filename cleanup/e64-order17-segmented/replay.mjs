import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function extract(s){const a=s.indexOf("namespace W402.LongestPath.Fixed.P17\n"),b=s.indexOf("end W402.LongestPath.Fixed.P17",a);if(a<0||b<0)throw Error("packet boundary");return s.slice(a,b+"end W402.LongestPath.Fixed.P17".length)}
function replay(source,order=17,limit=160){
const check=(c,m)=>{if(!c)throw Error(String(m))}, R=n=>Array.from({length:n},(_,i)=>i), rev=a=>a.slice().reverse();
const [pg,ts]=source.split("def packet :");let pages=[...pg.matchAll(/0x[0-9a-f]+/g)].map(x=>BigInt(x[0]));pages[pages.length-1]<<=BigInt(pg.match(/<<< (\d+)\)/)?.[1]||0);
const wire=pages.map(x=>x.toString(2).padStart(8192,"0")).join(""), [opT,oldT,mapT,pathT,keepT,common]=[...ts.matchAll(/0x[0-9a-f]+/g)].map(x=>BigInt(x[0]));
const digit=(t,w,i)=>Number((t>>BigInt(w*i))&((1n<<BigInt(w))-1n));
const field=(i,n)=>{check(i>=0&&i+n<=wire.length,"field");return[n?parseInt(wire.slice(i,i+n),2):0,i+n]};
const sym=(t,i,w=8)=>{let n=0;for(let k=0;k<32;k++){const b=digit(t,w,2*n+Number(wire[i++]));if(b<2**(w-1))return[b,i];n=b-2**(w-1)}throw Error("Huffman")};
const nat=(t,i)=>{let [w,j]=sym(t,i),[v,k]=field(j,w);return[2**w+v-1,k]},coded=(t,c,i)=>{let [a,j]=sym(t,i);if(a<c)return[a,j];let [v,k]=field(j,a-c);return[c+2**(a-c)+v-1,k]};
function instruction(i){let [t,j]=sym(opT,i,9),op=t%128,dst=null;
if((op>=23&&op<=25)||op===47||op===48||op>=96){let u;[u,j]=coded(oldT,96,j);let r;if(op===23)r=0;else if(op===24)r=1;else if(op>=104)r=3+4*(op-104);else if(op>=96)r=2+2*(op-96);else{let k;[k,j]=sym(mapT,j);let z;if(k<8)z=digit(common,12,k);else{let x;[x,j]=field(j,k-8);z=2**(k-8)+x-1}r=op===25?2+2*z:op===47?3+4*z:5+4*z}return{copy:true,u:u%256,r,dst,end:j}}
if(t<128){[dst,j]=nat(keepT,j);dst%=256}
let u,r;if(op>=75){u=op-75;r=[0]}else if(op>=50){u=op-50;let n;[n,j]=coded(pathT,24,j);r=[];for(let k=0;k<n;k++){let x;[x,j]=coded(pathT,24,j);r.push(x)}}else if(op>=26){u=op-26;let x;[x,j]=coded(pathT,24,j);r=[x]}else{check(op>=2,"opcode");u=op-2;r=[]}return{copy:false,u,r,dst,end:j}}
function* bits(x){while(x){let l=x&-x;yield 31-Math.clz32(l);x^=l}}
const pop=x=>[...bits(x)].length,row=(b,i)=>i>=0&&i<b[0]?Number((b[1]>>BigInt(22*i))&((1n<<BigInt(b[0]))-1n)):0,edge=(b,i,j)=>!!(row(b,i)&(1<<j));
function successors(b,p){let z=[];for(let i=0;i<p.length-2;i++)if(edge(b,p.at(-1),p[i]))z.push([...p.slice(0,i+1),...rev(p.slice(i+1))]);for(let i=2;i<p.length;i++)if(edge(b,p[0],p[i]))z.push([...rev(p.slice(0,i)),...p.slice(i)]);return z}
function finish(b,u,p,d){if(p.length&&(u===p[0]||u===p.at(-1)))return p;if(d&&p.length)for(let q of successors(b,p)){let z=finish(b,u,q,d-1);if(z.length)return z}return[]}
function route(b,u,c){let p=R(order);for(let f=0;f<128;f++){if(c===0)return u<order?finish(b,u,p,2):p;if(!p.length)return[];let opts;if(u<order)opts=successors(b,p);else{opts=[rev(p)];for(let i=0;i<p.length-2;i++)if(edge(b,p.at(-1),p[i]))opts.push([...p.slice(0,i+1),...rev(p.slice(i+1))])}if(!opts.length)return[];let k=(c-1)%opts.length;c=Math.floor((c-1)/opts.length);p=opts[k]}return[]}
function cuts(b,im){let a=[],z=[],c=[];for(let k=order-2;k>0;k--)if(edge(b,im.at(-1),im[k-1]))a.push(k);for(let k=2;k<order;k++)if(edge(b,im[0],im[k]))z.push(k);if(edge(b,im[0],im.at(-1)))c=R(order).slice(1);return[[a,1],[z,2],[a,6],[z,5],[c,3],[c,4]].flatMap(([v,f])=>v.map(k=>[k,f]))}
function rot([k,f]){let a=R(k),z=R(order).slice(k);if(f&2)a.reverse();if(f&1)z.reverse();return f&4?[...z,...a]:[...a,...z]}
function image(b,c){let p=R(order);if(c===0)return p;if(c===1)return rev(p);if(c%2===0)return rot(cuts(b,p)[(c-2)/2]||[0,0]);if(c%4===3){let cs=cuts(b,p),r=(c-3)/4,k=cs.length?r%cs.length:r,a=rot(cs[k]||[0,0]);return rot(cuts(b,a)[cs.length?Math.floor(r/cs.length):0]||[0,0]).map(i=>a[i])}
c=(c-5)/4;let r=Math.floor(c/2),k=r%order,v=k%2===0?Math.floor(k/2):order-1-Math.floor(k/2);r=Math.floor(r/order);let seen=1<<v; p=[v];let up=true;for(let i=0;i<order-1;i++){let av=row(b,v)&((1<<order)-1)&~seen,a=up?v+1:Math.max(0,v-1),z=up?Math.max(0,v-1):v+1,opts=[...(av&(1<<a)?[a]:[]),...(av&(1<<z)?[z]:[]),...bits(av&~((1<<a)|(1<<z)))],n=0;if(opts.length){n=opts[r%opts.length];r=Math.floor(r/opts.length)}up=v<n;v=n;seen|=1<<v;p.push(v)}return c%2?rev(p):p}
const freshCounts=()=>({nodes:0,pivot:0,copy:0,inclusion:0,embedding:0,seals:0,children:0,maxDepth:0,dfs:0});let counts=freshCounts(),seen=new Set();
function embed(a,b,c){if(a[0]<=b[0]&&(a[1]&b[1])===a[1]&&(a[2]&b[2])===a[2]){counts.inclusion++;return true}let im=[...image(b,c),...R(22).slice(order)].slice(0,a[0]);let ok=new Set(im).size===im.length&&im.every(v=>v>=0&&v<b[0])&&R(a[0]).every(i=>(!(a[2]&(1<<i))||b[2]&(1<<im[i]))&&[...bits(row(a,i))].every(j=>edge(b,im[i],im[j])));if(ok)counts.embedding++;return !!ok}
function endpoints(rows,k,v,used,active){counts.dfs++;if(!(active&~used))return active;if(k===1)return active&~(rows[v]&~used);for(let w of bits(rows[v]&~used)){active=endpoints(rows,k-1,w,used|(1<<w),active);if(!active)break}return active}
function split(b,u,rs,off){let[n,e,m]=b,rows=R(n).map(i=>row(b,i)),deg=rows.map(pop);check(u>=0&&u<n&&!(m&(1<<u))&&deg[u]<3,"pivot "+off);let flags=new Set();for(let c of rs){let p=route(b,u,c);if(p.length===order&&new Set(p).size===order&&p.every(v=>v>=0&&v<order)&&p.slice(1).every((v,i)=>edge(b,p[i],v)))for(let v of[p[0],p.at(-1)])if(u>=order||u===v)flags.add(v)}
let hazard=m;for(let i=0;i<n;i++)if(deg[i]>=4)hazard|=1<<i;let keep=0;for(let j=0;j<n;j++){let reject=((m&(1<<j))&&deg[j]>=2)||(deg[j]>=3&&(rows[j]&hazard));if(j!==u&&!edge(b,u,j)&&!reject&&(j<order||!flags.has(u))&&(u<order||!flags.has(j)))keep|=1<<j}for(let k of[3,7,15])keep=endpoints(rows,k,u,1<<u,keep);
let out=[];if(deg[u]===2&&pop(m)<2&&!(rows[u]&hazard))out.push([n,e,m|(1<<u)]);for(let j of bits(keep))out.push([n,e|(1n<<BigInt(22*u+j))|(1n<<BigInt(22*j+u)),m]);if(n<21&&!flags.has(u))out.push([n+1,e|(1n<<BigInt(22*u+n))|(1n<<BigInt(22*n+u)),m]);counts.children+=out.length;return out}
const equal=(a,b)=>!!a&&!!b&&a[0]===b[0]&&a[1]===b[1]&&a[2]===b[2];let root=[order,0n,0];for(let i=0;i<order-1;i++)root[1]|=(1n<<BigInt(22*i+i+1))|(1n<<BigInt(22*(i+1)+i));
function build(b,off,c,dep=0){check(dep<128&&off<wire.length&&!seen.has(off),"tree bounds "+off);seen.add(off);counts.nodes++;counts.maxDepth=Math.max(counts.maxDepth,dep);let x=instruction(off),end=x.end,children=[];if(x.copy){counts.copy++;check(c.has(x.u)&&embed(c.get(x.u),b,x.r),"reference "+off)}else{counts.pivot++;for(let ch of split(b,x.u,x.r,off)){let t=build(ch,end,c,dep+1);children.push(t);end=t.end}}if(x.dst!==null){c.set(x.dst,b);counts.seals++}return{b,off,end,read:x.copy?x.u:null,dst:x.dst,children,n:1+children.reduce((a,t)=>a+t.n,0)}}
let tree=build(root,0,new Map()),physical={...counts};check(!wire.slice(tree.end).includes("1"),"trailing bits");
let boards=[],ids=new Map(),tasks=[],known=new Set(),sizes=[];
function bid(b){let k=`${b[0]}:${b[1].toString(16)}:${b[2]}`;if(!ids.has(k)){ids.set(k,boards.length);boards.push(b)}return ids.get(k)}
function* events(t){if(t.read!==null)yield["read",t.read,null];for(let ch of t.children)yield* events(ch);if(t.dst!==null)yield["write",t.dst,t.b]}
function append(t,n){let req=t[0]==="block"?t[3].map(x=>x[1]):t[3],out=t[0]==="block"?[t[1],...t[4].map(x=>x[1])]:[t[1]];check(req.every(x=>known.has(x)),"unknown prerequisite");for(let x of out)known.add(x);tasks.push(t);sizes.push(n)}
function emit(t,c){if(t.n<=limit){let ins=new Map(),outs=new Map();for(let[op,k,b]of events(t)){if(op==="read"){check(c.has(k),"unknown slot");if(!outs.has(k))ins.set(k,c.get(k))}else{c.set(k,b);outs.set(k,b)}}const pairs=m=>[...m].sort((a,b)=>a[0]-b[0]).map(([k,b])=>[k,bid(b)]);append(["block",bid(t.b),t.off,pairs(ins),pairs(outs)],t.n)}else{check(t.read===null&&t.children.length,"unsplittable");for(let ch of t.children)emit(ch,c);append(["combine",bid(t.b),t.off,t.children.map(ch=>bid(ch.b))],1);if(t.dst!==null)c.set(t.dst,t.b)}}
emit(tree,new Map());check(sizes.reduce((a,b)=>a+b,0)===physical.nodes,"node accounting");
let verified=new Set(),intervals=[];seen=new Set();counts=freshCounts();
for(let[i,t]of tasks.entries()){let[kind,id,off,...args]=t,end;if(kind==="block"){let[ins,outs]=args;check(ins.every(x=>verified.has(x[1])),"block prerequisites");let c=new Map(ins.map(([k,id])=>[k,boards[id]])),b=build(boards[id],off,c);end=b.end;check(b.n===sizes[i],"block size");for(let[k,id]of outs){check(equal(c.get(k),boards[id]),"bad export");verified.add(id)}}else{let ch=args[0],x=instruction(off);check(ch.every(id=>verified.has(id))&&!x.copy,"combine prereq");let actual=split(boards[id],x.u,x.r,off);check(actual.length===ch.length&&actual.every((v,j)=>equal(v,boards[ch[j]])),"combine children");end=x.end}verified.add(id);intervals.push([off,end])}
intervals.sort((a,b)=>a[0]-b[0]);check(intervals[0][0]===0&&intervals.at(-1)[1]===tree.end&&intervals.slice(1).every((x,i)=>x[0]===intervals[i][1]),"intervals");let rootId=bid(root);check(verified.has(rootId)&&verified.size===boards.length,`closed ${verified.size}/${boards.length}, root ${rootId}`);
return{boards:boards.map(([n,e,m])=>[n,"0x"+e.toString(16),"0x"+m.toString(16)]),tasks,sizes,rootId,summary:{order,threshold:limit,physical,wireBits:tree.end,padding:wire.length-tree.end,boards:boards.length,tasks:tasks.length,combines:tasks.filter(t=>t[0]==="combine").length,maxTask:Math.max(...sizes),replayedBlockNodes:counts.nodes,closed:verified.size}}
}
function materialize(raw,support,packet,data){
const id="Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H3.R1",ns="OMA.R_"+id.replaceAll(".","_"),m="OMAReductions.R_"+id.replaceAll(".","_");
const prefix=raw.slice(0,raw.indexOf("namespace W402.LongestPath.Fixed.P13\n")).replace(/^import OMAReductions\.[^\n]+/,`import ${m}`).replace("/-! Finite graph certificates","/- Finite graph certificates");
const p=packet.replace(/set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : \(packet\.visit 17\)\.isSome = true := by\n  decide \+kernel\n\n/,"");if(p===packet)throw Error("packet proof boundary");
function choose(xs,lo=0){if(xs.length===1)return xs[0];let k=Math.floor(xs.length/2);return `(if i < ${lo+k} then ${choose(xs.slice(0,k),lo)} else ${choose(xs.slice(k),lo+k)})`}
const pairs=xs=>"["+xs.map(([a,b])=>`(${a}, ${b})`).join(", ")+"]";
const bLit=data.boards.map(([n,e,m])=>`⟨${n}, ${e}, ${m}⟩`),tLit=data.tasks.map(t=>t[0]==="block"?`Task.block ${t[1]} ${t[2]} ${pairs(t[3])} ${pairs(t[4])}`:`Task.combine ${t[1]} ${t[2]} [${t[3].join(", ")}]`);
const header=`namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open W402.SlotMemo
open SimpleGraph

deriving instance DecidableEq for PackedBoard

inductive Task where
  | block (root offset : Nat) (inputs outputs : List (Nat × Nat))
  | combine (root offset : Nat) (children : List Nat)

structure Data where
  recordCount : Nat
  rootId : Nat
  board : Nat → Nat → PackedBoard
  task : Nat → Task

private def board17 (i : Nat) : PackedBoard :=
  ${choose(bLit)}

private def task17 (i : Nat) : Task :=
  ${choose(tLit)}

def p17 : Data := ⟨${data.tasks.length}, ${data.rootId}, fun _ i => board17 i, task17⟩

`;
const generic=support.slice(support.indexOf("private def Data.tasks"));if(!generic.includes("private theorem Data.excludes"))throw Error("support boundary");
const prog="localCheck (program 17 8 P17.packet.destination (P17.packet.read 17)) (p17.board 17)",opts="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
const chunks=[];for(let i=0;i<data.tasks.length;i+=8)chunks.push([i,Math.min(8,data.tasks.length-i)]);
let cert="namespace W402.LongestPath.Fixed.BlockPlanData\nopen W402.LongestPath\nopen SimpleGraph\n\n";
for(let[k,[lo,n]]of chunks.entries())cert+=opts+`private theorem local17Chunk${k} (j : Fin ${n}) :
    ${prog} (p17.task (${lo} + j.val)) = true := by
  fin_cases j <;> decide +kernel

`;
function dispatch(lo,hi,ind="  "){if(hi-lo===1){let[start,n]=chunks[lo];return [`have hj : i.val - ${start} < ${n} := by omega`,`have heq : ${start} + (i.val - ${start}) = i.val := by omega`,`have h := local17Chunk${lo} ⟨i.val - ${start}, hj⟩`,`change ${prog} (p17.task (${start} + (i.val - ${start}))) = true at h`,`rw [heq] at h`,`exact h`].map(x=>ind+x+"\n").join("")}let mid=Math.floor((lo+hi)/2),cut=chunks[mid][0];return ind+`by_cases hcut${cut} : i.val < ${cut}\n`+ind+"·\n"+dispatch(lo,mid,ind+"  ")+ind+"·\n"+dispatch(mid,hi,ind+"  ")}
cert+=opts+`theorem local17 (i : Fin ${data.tasks.length}) :
    ${prog} (p17.task i.val) = true := by
  have ib := i.isLt
`+dispatch(0,chunks.length)+"\n"+opts+`theorem schedule17 : p17.globalCheck = true := by decide +kernel

`+opts+`theorem root17 : p17.board 17 p17.rootId = PackedBoard.pack (pathDiagram 17) := by decide +kernel

theorem segmented_order17 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17) :
    ¬ Nonempty (((PackedBoard.pack (pathDiagram 17)).diagram).Real G.Adj (fun v => G.degree v)) :=
  Data.excludes G rules 17 P17.packet p17 maximal local17 schedule17 root17

end W402.LongestPath.Fixed.BlockPlanData

open SimpleGraph W402.LongestPath W402.LongestPath.Fixed
open W402.LongestPath.Fixed.BlockPlanData

theorem OMA.solution : ${ns}.H1 := by
  intro X _ K _ a b bound _ _ _ floor exceptional separated near independent xs simple chain maximal eq
  classical
  by_contra absent
  let rules : Restrictions K a b := {
    cap := bound
    floor := floor
    exceptions := exceptional
    separated := separated
    near := near
    independent := independent
    free := fun e lower cycle => absent ⟨e,lower,cycle⟩
  }
  have longest : Longest K.Adj xs := ⟨simple,chain,maximal⟩
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  have maxN : ∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ 17 := by
    simpa only [eq] using maximal
  have realN : Nonempty (((PackedBoard.pack (pathDiagram 17)).diagram).Real K.Adj (fun v => K.degree v)) := by
    rw [← eq]
    exact PackedBoard.real_pack (simple.length_le_card.trans bound) placed
  exact segmented_order17 K rules maxN realN
`;
return prefix+p+"\n\n"+header+generic+"\n\n"+cert
}
const raw=readFileSync(process.argv[2],'utf8'),support=readFileSync(process.argv[3],'utf8'),packet=extract(raw),data=replay(packet),candidate=materialize(raw,support,packet,data);writeFileSync(process.argv[4],candidate);writeFileSync(process.argv[5],JSON.stringify(data,null,2)+"\n");console.log(JSON.stringify({...data.summary,bytes:Buffer.byteLength(candidate),sha256:createHash('sha256').update(candidate).digest('hex')},null,2));
