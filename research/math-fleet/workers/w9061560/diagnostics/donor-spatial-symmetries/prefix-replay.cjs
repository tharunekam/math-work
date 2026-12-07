"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const root=__dirname,sha=(x)=>crypto.createHash("sha256").update(x).digest("hex");
function checkPrefixEmbeddings(){
 const N=217, ap=(x,y,z)=>{const [a,b,c]=[x,y,z].sort((i,j)=>i-j);return a<b&&b-a===c-b;},sites=n=>Array.from({length:n},(_,i)=>i);
 function incidences(n){let count=0,ds=Array(n).fill(0);for(let d=1;2*d<n;d++)for(let a=0;a+2*d<n;a++){for(let j=0;j<3;j++)ds[a+j*d]++;count++;}return{count,ds};}
 function ok(p,s){if(!p)throw Error(s);}const p=incidences(N),b=incidences(N+1),all=sites(N);
 ok(p.count===11664&&b.count===11772,"Original triple counts");
 const holes=sites(N+1).filter(x=>b.count-b.ds[x]>=p.count);ok(holes.join()==="0,217","Endpoint erasure classification");
 const deg=k=>all.filter(x=>p.ds[x]===k),low=deg(108),l=deg(110),r=deg(114);ok(low.join()==="0,1,215,216","Minimum degree classes");
 const signatures=low.map(x=>({x,other:l.flatMap(a=>r.filter(z=>ap(x,a,z)).map(z=>[a,z]))}));ok(signatures.filter(x=>x.other.length).map(x=>x.x).join()==="0,216","Endpoint invariant");
 ok(all.some(x=>ap(0,1,x))&&!all.some(x=>ap(0,215,x)),"Pin site 1");
 for(let j=1;j<216;j++){const nxt=all.filter(i=>i>j&&ap(j-1,j,i));ok(nxt.join()===String(j+1),"Pin next site "+j);}
 return{prefix_sites:N,full_sites:N+1,prefix_red_triples:p.count,full_red_triples:b.count,omitted_sites:holes,minimum_degree_sites:low,degree_110_sites:l,degree_114_sites:r,endpoint_invariant:signatures,embeddings:["x","216-x","x+1","217-x"]};
}

function scanPrefixOnRealPacketBoards(source, bodies){
 const rules=[],triple=[],blue=[];
 function splitPremises(s){
  let buf="",depth=0;const arr=[];for(const c of s.slice(s.indexOf(",")+1)){if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c==="→"&&depth===0){arr.push(buf.trim().replace(/\s+/g," "));buf="";}else buf+=c;}arr.push(buf.trim().replace(/\s+/g," "));return arr;
 }
 function units(s){
  const assumed=[];const unit=(t)=>{let m=/^[cr] (\d+) = (true|false)$/.exec(t)||/^[cr] \(Fin\.ofNat 217 (\d+)\) = (true|false)$/.exec(t);return m&&[Number(m[1]),m[2]==="true"];};
  for(const p of splitPremises(s)){if(p.startsWith("∃"))break;const x=unit(p);if(x){assumed.push(x);continue;}
   let m=/^\(∀ i : Fin 217, (\d+) < i\.val → i\.val < (\d+) → r i = false\)$/.exec(p)||/^\(∀ i : Nat, (\d+) < i → i < (\d+) → c i = false\)$/.exec(p);
   if(m){for(let j=+m[1]+1;j<+m[2];j++)assumed.push([j,false]);continue;}
   if(p.startsWith("(")&&p.endsWith(")")&&p.includes(" ∧ ")){const xs=p.slice(1,-1).split(" ∧ ").map(unit);if(xs.every(Boolean))assumed.push(...xs);}
  }
  if(s.includes("∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,")&&s.includes("(217 - (2 - t.val) * d.val)) = true"))assumed.push([217,true]);
  if(s.includes("∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,")&&s.includes("(217 - (14 - t.val) * d.val)) = false"))assumed.push([217,false]);
  return assumed;
 }

 for(let d=1;2*d<218;d++)for(let a=0;a+2*d<218;a++)triple.push([a,a+d,a+2*d]);
 for(let d=1;14*d<218;d++)for(let a=0;a+14*d<218;a++)blue.push(Array.from({length:15},(_,i)=>a+i*d));
 const steps=[x=>x,x=>216-x,x=>x+1,x=>217-x];
 for(const row of bodies.filter(x=>x.body.startsWith("∀ r : Fin 217"))){let unit=units(row.body).filter(x=>x[0]<217);let R=row.body.includes("(217 - (2 - t.val) * d.val)) = true");const len=R?2:14,max=R?108:15;
  if(!R&&!row.body.includes("(217 - (14 - t.val) * d.val)) = false"))throw Error("Unexpected goal");
  for(let m=0;m<4;m++){let f=steps[m],need=unit.map(([x,v])=>[f(x),v?1:0]),terms=Array.from({length:max},(_,i)=>Array.from({length:len},(_,j)=>f(217-(len-j)*(i+1))));rules.push({proof:row.proof,embedding:m,c:R?1:0,need,terms});}
 }
 const rs=[...source.matchAll(/private theorem (segment[0-9]+_[0-9]+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\)/g)];
 let active=0,immediate=0,forced=0,closed=[],examples=[],active_donors=[],peak=0;
 for(const [,name,rb,bb] of rs){if((BigInt(rb)&BigInt(bb))!==0n || (BigInt(rb)|BigInt(bb))>>218n) throw Error("Invalid source color masks");const c=new Int8Array(218).fill(-1);for(const [v,b]of [[1,BigInt(rb)],[0,BigInt(bb)]])for(let i=0;i<218;i++)if((b>>BigInt(i))&1n)c[i]=v;
 let stop=false,got=false,forcedThis=0;
 for(let epoch=0;epoch<=218&&!stop;epoch++){
 let add=0;for(const [need,forbid]of [[triple,1],[blue,0]]){for(const e of need){let absent=0,last=0,blocked=false;for(const x of e){if(c[x]===1-forbid){blocked=true;break;}if(c[x]<0){last=x;absent++;if(absent>1)break;}}if(blocked||absent>1)continue;if(absent===0){closed.push([name,got?"unit propagation after donor":"ordinary unit propagation"]);stop=true;break;}c[last]=1-forbid;add++;}if(stop)break;}if(stop||add)continue;
 let was=0;for(const rule of rules){if(rule.need.some(([x,v])=>c[x]!==v))continue;if(!got){active++;got=true;}was++;const valid=rule.terms.filter(e=>e.every(x=>c[x]!==1-rule.c));active_donors.push({packet:name,proof:rule.proof,embedding:rule.embedding,near_progressions:valid.length,unconstrained:valid.filter(e=>e.some(x=>c[x]===-1)).length});if(!valid.length){closed.push([name,rule.proof,rule.embedding]);immediate++;stop=true;break;}let common=valid[0].filter(x=>c[x]===-1&&valid.every(e=>e.includes(x)));for(const x of common){c[x]=rule.c;forcedThis++;add++;if(examples.length<10)examples.push([name,rule.proof,rule.embedding,x,rule.c,valid.length]);}}peak=Math.max(peak,was);if(!add||stop)break;
 }forced+=forcedThis;
 }
 return{packet_boards:rs.length,prefix_directions:rules.length,boards_matching_literal_antecedents:active,most_active_on_one_board:peak,complete_donor_closures:immediate,unit_literals_in_all_remaining_near_progressions:forced,total_closed:closed.length,examples,active_donors,closed};
}

const saved=JSON.parse(fs.readFileSync(path.join(root,"prefix-result.json")));const input=fs.readFileSync(path.join(root,"registered-inputs.json"));if(sha(input)!==saved.registered_source_sha256)throw Error("Registered source data changed");
const open=JSON.parse(input),got={...saved,embedding_geometry:checkPrefixEmbeddings(),leaves:{}};
for(const k of ["H1","H2","H3","H4"]){const buf=fs.readFileSync(path.join(root,"..","single-packet-proof",k+".lean")),p=saved.leaf_sources[k];if(buf.length!==p.bytes||sha(buf)!==p.sha256||crypto.createHash("sha1").update("blob "+buf.length+String.fromCharCode(0)).update(buf).digest("hex")!==p.git)throw Error("Real packet proof source mismatch: "+k);got.leaves[k]=scanPrefixOnRealPacketBoards(buf.toString("utf8"),open);}
if(JSON.stringify(got)!==JSON.stringify(saved))throw Error("Prefix classifications or root cases changed");
console.log(JSON.stringify({embeddings:got.embedding_geometry.embeddings,leaves:Object.fromEntries(Object.entries(got.leaves).map(([k,x])=>[k,{packets:x.packet_boards,active:x.boards_matching_literal_antecedents,forced:x.unit_literals_in_all_remaining_near_progressions,closed:x.total_closed}]))}));
