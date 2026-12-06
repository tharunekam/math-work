import {readFile,writeFile} from "node:fs/promises";

async function buildNineAutomaton(delay){const n=9,B=2,S=2**20,mask=S-1,groups=Array.from({length:10},()=>[]);for(let x=0;x<S;x++){let d=delay[x%128];if(d>=7)groups[d].push(x)}
 function nx(x,d){while(d--)x=(((x<<1)|1)^(x|(x>>>1)))>>>0;return(x>>>2)&mask}
 function ext(x,d,w){let a=x>>>0,b=Math.floor(x/4294967296);while(d--){const z=(((a<<1)|1)^(a|(a>>>1)|(b<<31)))>>>0;b=(((b<<1)|(a>>>31))^(b|(b>>>1)))>>>0;a=z}return((((a>>>2)|(b<<30))>>>0)+(b>>>2)*4294967296)%2**w}
 const base=Array.from({length:n+1},()=>[]);for(let t=1;t<=n;t++){for(let b=0;b<=B;b++){const live=new Uint8Array(S),states=[];for(let d=9-b;d<=9;d++){
   if(t===1){for(const x of groups[d]){live[x]=1;states.push(x)}continue}
   const sub=base[t-1][b+d-9],low=new Uint8Array(2**(18-d)),mk=low.length-1;for(const x of sub.states)low[x&mk]=1;if(!sub.states.length)continue;
   for(const x of groups[d]){if(!low[nx(x,d)&mk])continue;for(let h=0;h<2**(d+2);h++)if(sub.live[nx(x+h*S,d)]){live[x]=1;states.push(x);break}}
  }base[t][b]={live,states};}await new Promise(r=>setTimeout(r,0));}
 const W=29,m=Array.from({length:W+1},()=>Array.from({length:n+1},()=>Array.from({length:B+1},()=>new Map())));let probes=0;
 function test(x,w,t,b){if(!base[t][b].live[x%S])return false;if(w===20||t<=2)return true;
  const rec=m[w][t][b];if(rec.has(x))return rec.get(x);let ok=false;
  if(test(x%2**(w-1),w-1,t,b)){const d=delay[x%128],rem=b+d-9;if(rem<0)throw Error("bad base delay");for(let h=0;h<2**(d+2);h++){probes++;if(test(ext(x+h*2**w,d,w),w,t-1,rem)){ok=true;break}}}
  rec.set(x,ok);return ok;}
 let roots=base[n][B].states;const sizes=[[20,roots.length,0]];let max=20;
 for(let w=21;w<=W&&roots.length;w++){const out=[];for(const p of roots)for(const x of [p,p+2**(w-1)])if(test(x,w,n,B))out.push(x);roots=out;sizes.push([w,roots.length,probes]);max=w;await new Promise(r=>setTimeout(r,0));}
 if(roots.length)throw Error("Unresolved nine-block high scores");const nodes=[],indices=new Map();
 function intern(bit,lo,hi){if(lo===hi)return lo;const key=bit+","+lo+","+hi;let i=indices.get(key);if(i===undefined){i=nodes.length+2;indices.set(key,i);nodes.push([bit,lo,hi]);}return i}
 function compress(a,last,floor){let s=a;for(let bit=last;bit>=floor;bit--){const h=s.length/2,b=new Uint32Array(h);for(let j=0;j<h;j++)b[j]=intern(bit,s[j],s[j+h]);s=b}return s[0]}
 const stageRoots=[[1,1,1]],removed=[];for(let t=1;t<=n;t++){const row=[],drop=[];for(let b=0;b<=B;b++){const extras=new Map();let count=0;
  for(let w=21;w<=max;w++)for(const[x,ok]of m[w][t][b])if(!ok){const p=x%S;if(!base[t][b].live[p])throw Error("Unneeded removal");if(!extras.has(p))extras.set(p,new Uint8Array(2**(max-20)).fill(1));const bits=extras.get(p);for(let k=Math.floor(x/S);k<bits.length;k+=2**(w-20))bits[k]=0;count++}
  const truth=Uint32Array.from(base[t][b].live);for(const[p,bits]of extras)truth[p]=compress(bits,max-1,20);row.push(compress(truth,19,0));drop.push(count);
 }stageRoots.push(row);removed.push(drop);await new Promise(r=>setTimeout(r,0));}
 if(stageRoots[n][B]!==0)throw Error("Root unable to exclude total 79");
 return{width:max,terminals:2,nodes,root:0,stageRoots,removed,sizes,baseCounts:base.slice(1).map(r=>r.map(x=>x.states.length))}}

async function crossCover(bdd,delay){const D=bdd.nodes,R=bdd.stageRoots,W=bdd.width,off=2;const bit=new Uint8Array(D.length+2),low=new Uint16Array(D.length+2),high=new Uint16Array(D.length+2);for(let i=0;i<D.length;i++){bit[i+2]=D[i][0];low[i+2]=D[i][1];high[i+2]=D[i][2]}function advance(n,k,v){return n<2||bit[n]!==k?n:v?high[n]:low[n]}function reset(x,d){let a=x>>>0,b=Math.floor(x/4294967296);while(d--){const t=(((a<<1)|1)^(a|(a>>>1)|(b<<31)))>>>0;b=(((b<<1)|(a>>>31))^(b|(b>>>1)))>>>0;a=t}return((a>>>2)|(b<<30))>>>0}
 const cache=new Map(),families=[];let totalNodes=0,totalLeaves=0;for(let t=1;t<=9;t++)for(let budget=0;budget<=2;budget++)for(let p=0;p<128;p++){const d=delay[p];if(d+budget<9)continue;const old=R[t][budget],next=R[t-1][budget+d-9],id=[old,next,p].join(",");if(cache.has(id)){families.push({t,budget,p,d,proof:cache.get(id)});continue}const proof=cache.size;cache.set(id,proof);let first=old;for(let k=0;k<7;k++)first=advance(first,k,(p>>>k)&1);
 let count=0,leaves=0,depth=0;const hist={};function visit(k,x,a,b){count++;if(a===1||b===0){leaves++;hist[k]=(hist[k]||0)+1;depth=Math.max(k,depth);return}if(k===W+d+2)throw Error("Unsafe finite mask inclusion "+JSON.stringify([t,budget,p,k,x,a,b]));const y=k-d-2;for(let f=0;f<2;f++){const xx=x+f*2**k;visit(k+1,xx,advance(a,k,f),y<0?b:advance(b,y,(reset(xx,d)>>>y)&1))}}
 visit(7,p,first,next);families.push({t,budget,p,d,old,next,proof,nodes:count,leaves,depth,hist});totalNodes+=count;totalLeaves+=leaves;if(proof%20===0)await new Promise(r=>setTimeout(r,0))}
 return{families,unique:cache.size,total_families:families.length,nodes:totalNodes,leaves:totalLeaves}}

function makeMonitor(bdd){const N=bdd.nodes.length+2,bits=Math.ceil(Math.log2(N)),scale=2**bits,width=5+2*bits;let packed=0n;for(let i=bdd.nodes.length-1;i>=0;i--){const[k,l,r]=bdd.nodes[i];if(l>=i+2||r>=i+2||k>=bdd.width)throw Error("bad BDD");packed=(packed<<BigInt(width))+BigInt(k+32*l+32*scale*r)}
 const rows=["import W51BooleanPrefixModel","import W51ResetDeficit","","/-! Finite Boolean masks for nine successive reset deficits. -/","namespace W51.NineMasks","open W51.BooleanPrefixModel W51.ResetDeficit W51.CrossPrefix","","private def data : Nat := 0x"+packed.toString(16),"private def entry (n : Nat) : Nat := data >>> ("+width+"*(n-2))","private def bit (n : Nat) : Nat := entry n%32","private def lo (n : Nat) : Nat := (entry n/32)%"+scale,"private def hi (n : Nat) : Nat := (entry n/"+32*scale+")%"+scale,"private def shape (n : Nat) : Prop := n<2 ∨ (lo n<n ∧ hi n<n)","private instance (n : Nat) : Decidable (shape n) := by unfold shape; infer_instance","","set_option maxRecDepth 100000","set_option maxHeartbeats 0","",`private theorem combine {s l r : Nat}
    (left : ∀ i : Fin l, shape (s+i.val))
    (right : ∀ i : Fin r, shape ((s+l)+i.val)) :
    ∀ i : Fin (l+r), shape (s+i.val) := by
  intro i
  by_cases low : i.val<l
  · exact left ⟨i.val,low⟩
  · let j : Fin r := ⟨i.val-l,by have := i.isLt; omega⟩
    have atPosition : (s+l)+j.val=s+i.val := by dsimp only [j]; omega
    rw [←atPosition]
    exact right j`,""];
 let leaves=0,joins=0;function visit(s,n){if(n<=128){const id="part"+leaves++;rows.push("private theorem "+id+" : ∀ j : Fin "+n+", shape ("+s+"+j.val) := by decide +kernel");return id}const l=Math.floor(n/2),r=n-l,x=visit(s,l),y=visit(s+l,r),id="group"+joins++;rows.push("private theorem "+id+" : ∀ j : Fin "+n+", shape ("+s+"+j.val) :=","  combine (s := "+s+") (l := "+l+") (r := "+r+") "+x+" "+y);return id}const top=visit(0,N);
 rows.push("","def diagram : Diagram where","  size := "+N,"  width := "+bdd.width,"  bit := bit","  low := lo","  high := hi","  leaves := by decide","  smaller := by","    intro n inner valid","    have good : shape n := by simpa only [Nat.zero_add] using "+top+" ⟨n,valid⟩","    rcases good with leaf|children","    · omega","    · exact children","","def root (t b : Nat) : Nat :=","  match t,b with");
 for(let t=0;t<bdd.stageRoots.length;t++){const line=bdd.stageRoots[t];if(line.every(v=>v===line[0]))rows.push("  | "+t+",_ => "+line[0]);else for(let b=0;b<3;b++)rows.push("  | "+t+","+b+" => "+line[b])}rows.push("  | _,_ => 0","","private theorem inside : ∀ t : Fin 10, ∀ b : Fin 3, root t.val b.val<"+N+" := by decide +kernel","","def monitor : Monitor 9 2 where","  diagram := model diagram","  root := root","  source_zero := rfl","  target_zero := rfl","  valid := fun t b ht hb => inside ⟨t,by omega⟩ ⟨b,by omega⟩","  start := fun word _ _ => leaf_value diagram word 1 (by decide)","  empty := fun word => leaf_value diagram word 0 (by decide)","","#print axioms diagram","#print axioms root","#print axioms monitor","end W51.NineMasks","");return rows.join("\n")}

const [path,out]=process.argv.slice(2);
if(!path)throw Error("Supply W51BlackPairDelay.lean and optionally the generated W51NineMasks.lean output path.");
const table=BigInt((await readFile(path,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(table>>BigInt(4*i)&15n));
const bdd=await buildNineAutomaton(delay),rep=await crossCover(bdd,delay);
if(bdd.width!==26||bdd.nodes.length!==6028||rep.unique!==365||rep.leaves!==2977621)throw Error("Changed verified diagram");
if(out)await writeFile(out,makeMonitor(bdd));
const result={width:bdd.width,terminals:2,records:bdd.nodes.length,stageRoots:bdd.stageRoots,removals:bdd.removed,baseCounts:bdd.baseCounts,levels:bdd.sizes,symbolic_cover:{unique:rep.unique,total:rep.total_families,nodes:rep.nodes,leaves:rep.leaves},families:rep.families,kernel_verified:false,root_proved:false};
console.log(JSON.stringify(result,null,2));
