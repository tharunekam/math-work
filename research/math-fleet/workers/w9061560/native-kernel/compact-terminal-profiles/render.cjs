"use strict";

async function certifiedTrace(profile, progress){
 const N=218, windows=[], contains=Array.from({length:N},()=>[]);
 for(let d=1;14*d<N;d++)for(let a=0;a+14*d<N;a++){const k=windows.length,cells=Array.from({length:15},(_,i)=>a+i*d);for(const x of cells)contains[x].push(k);windows.push({a,d,cells});}
 const forbids=new Int16Array(N*N*3).fill(-1);for(let x=0;x<N;x++)for(let y=0;y<N;y++)if(x!==y){const row=[2*y-x,2*x-y,(x+y)%2===0?(x+y)/2:-1];for(let k=0;k<3;k++)if(row[k]>=0&&row[k]<N)forbids[3*(N*x+y)+k]=row[k];}
 function blue(b,x){if(b.blue[x])return;b.blue[x]=1;for(const i of contains[x])if(b.count[i]!==255)b.count[i]--;}
 function red(b,x){if(b.blue[x])return false;if(b.red.includes(x))return true;for(const y of b.red){const h=3*(N*x+y);for(let k=0;k<3;k++)if(forbids[h+k]>=0)blue(b,forbids[h+k]);}b.red.push(x);for(const i of contains[x])b.count[i]=255;return !b.red.some(y=>b.blue[y]);}
 const points=new Uint32Array(N),touched=new Uint32Array(windows.length),decrease=new Uint8Array(windows.length);let stamp=0;
 function choose(b){let least=16,best=-1;for(let i=0;i<windows.length;i++){const n=b.count[i];if(n<least){least=n;best=i;if(!n)break;}}if(best<0)throw Error("satisfying board");if(least<=1)return [best,least];
   const tight=[],pool=[];for(let i=0;i<windows.length;i++){const n=b.count[i];if(n<=5)tight.push(i);if(n===least&&pool.length<36)pool.push(i);}if(pool.length<=1)return[best,least];const memo=new Int32Array(N).fill(-1);
   function pressure(x){if(memo[x]>=0)return memo[x];stamp++;let gained=0;
     for(const y of b.red){const h=(N*x+y)*3;for(let j=0;j<3;j++){const z=forbids[h+j];if(z<0||b.blue[z]||points[z]===stamp)continue;points[z]=stamp;gained++;if(b.red.includes(z))return memo[x]=1000000;for(const k of contains[z]){if(touched[k]!==stamp){decrease[k]=0;touched[k]=stamp;}decrease[k]++;}}}
     for(const k of tight){const w=windows[k],diff=x-w.a;if(diff>=0&&diff<=14*w.d&&diff%w.d===0)continue;const n=b.count[k]-(touched[k]===stamp?decrease[k]:0);if(!n)return memo[x]=1000000;if(n===1)gained+=256;if(n===2)gained+=24;if(n===3)gained+=2;}return memo[x]=gained;
   }
   let maximum=-1;for(const k of pool){let sum=0;for(const x of windows[k].cells)if(!b.blue[x])sum+=pressure(x);if(sum>maximum){best=k;maximum=sum;}}return[best,least];
 }
 const spec={4:[2614331,724137],6:[725449,196032],9:[821132,227308],11:[208474,56727],12:[56964,15434],13:[163697,44964],14:[56953,15487]}[profile], root={red:[],blue:new Uint8Array(N),count:new Uint8Array(windows.length).fill(15)};
 red(root,108);red(root,110);for(const x of[97,103,109,217])blue(root,x);for(let i=0;i<(profile===14?14:profile);i++)blue(root,56+2*i);if(profile!==14&&!red(root,56+2*profile))throw Error("root contradiction");
 const out=new Uint16Array(spec[0]),pending=[root];let n=0,terminal=0;while(pending.length){const b=pending.pop();if(n>=out.length)throw Error("node bound");const[k,m]=choose(b);out[n++]=k;if(!m)terminal++;else{const children=[];for(const x of windows[k].cells)if(!b.blue[x]){const next={red:b.red.slice(),blue:b.blue.slice(),count:b.count.slice()};if(red(next,x))children.push(next);blue(b,x);}for(let i=children.length-1;i>=0;i--)pending.push(children[i]);}
   if(n%4096===0&&progress)await progress(n);}
 if(n!==spec[0]||terminal!==spec[1])throw Error("original model count mismatch");return {out,terminal};
}

function dictionary(traces){const count=new Uint32Array(1590),words=[];for(let d=1;14*d<218;d++)for(let a=0;a+14*d<218;a++)words.push(((d-1)<<8)|a);for(const t of traces)for(let i=0;i<t.length;i++)count[t[i]]++;const queue=[];for(let i=0;i<count.length;i++)if(count[i])queue.push({id:i,f:count[i],x:i});let seq=count.length;while(queue.length>1){queue.sort((a,b)=>b.f-a.f||b.id-a.id);const a=queue.pop(),b=queue.pop();queue.push({id:seq++,f:a.f+b.f,a,b});}const nodes=[],codes=[];function visit(p,bits,len){if(p.x!=null){codes[p.x]=[bits,len];return 4096+words[p.x];}const i=nodes.length;nodes.push(null);nodes[i]=[visit(p.a,bits,len+1),visit(p.b,bits+(1<<len),len+1)];return i;}visit(queue[0],0,0);let full=0n,fast=0n;for(let i=nodes.length-1;i>=0;i--)for(let j=1;j>=0;j--)full=full<<13n|BigInt(nodes[i][j]);for(let i=255;i>=0;i--){let n=0,j=0;while(j<8&&n<4096){n=nodes[n][i>>j&1];j++;}fast=fast<<17n|BigInt(16*n+j);}const max=Math.max(...codes.filter(Boolean).map(x=>x[1]));return{words,nodes,codes,full:full.toString(16),fast:fast.toString(16),max};}

function renderer(profile,trace,book,threshold=1024,region=6000){const need=(ok,why)=>{if(!ok)throw Error(why)},point=x=>1n<<BigInt(x),mask=point(218)-1n;
 const reds=profile===14?[108,110]:[108,110,56+2*profile],blues=[97,103,109,217,...Array.from({length:profile},(_,i)=>56+2*i)],rm=reds.reduce((m,x)=>m|point(x),0n),bm=blues.reduce((m,x)=>m|point(x),0n);
 function red([b,m,t,e,o],x){const p=2*x-217,mir=p>=0?m<<BigInt(p):m>>BigInt(-p),mid=x%2?o<<BigInt((x+1)/2):e<<BigInt(x/2);return[b|((mir|(t>>BigInt(x))|mid)&(mask^point(x))),m|point(217-x),t|point(2*x),x%2?e:e|point(x/2),x%2?o|point((x-1)/2):o];}
 const blue=(s,x)=>[s[0]|point(x),...s.slice(1)],seed=reds.reduceRight((s,x)=>red(s,x),[bm,0n,0n,0n,0n]),end=new Int32Array(trace.length),height=new Uint8Array(trace.length);let terminal=0;
 function shape(i,s){need(i<trace.length,"geometry overread");const w=book.words[trace[i]],a=w&255,d=(w>>8)+1;need(a+14*d<218,"illegal AP");let j=i+1,h=1;for(let k=0;k<15;k++){const x=a+k*d;if(s[0]&point(x))continue;const first=j;j=shape(j,red(s,x));s=blue(s,x);h=Math.max(h,1+height[first]);}height[i]=h;end[i]=j;if(j===i+1)terminal++;return j;}need(shape(0,seed)===trace.length,"incomplete geometry");
 const alphabet=Array.from({length:93},(_,j)=>String.fromCharCode(33+j)).filter(c=>c!=='"'&&c!=="\\").join(""),packets=[],labels=[],ground=[],wordTotal=0;let packedCount=0,branches=0,terminals=0,chars=0;
 function pack(i,j){let n=0n;for(let k=j-1;k>=i;k--){const [value,len]=book.codes[trace[k]];n=n<<BigInt(len)|BigInt(value);}const pristine=n;let s="";do{s=alphabet[Number(n%91n)]+s;n/=91n;}while(n);let v=0n;for(const c of s){const x=c.charCodeAt(0);v=v*91n+BigInt(x-33-(x>34?1:0)-(x>92?1:0));}need(v===pristine,"base91");
  const table=BigInt("0x"+book.full),fast=BigInt("0x"+book.fast);for(let k=i;k<j;k++){const first=Number(fast>>(17n*(v&255n))&131071n);let node=first>>4;v>>=BigInt(first&15);let depth=0;while(node<4096){node=Number(table>>(13n*(BigInt(2*node)+(v&1n)))&8191n);v>>=1n;need(++depth<=(book.max-8),"invalid code");}need(node-4096===book.words[trace[k]],"unbound original window");}need(v===0n,"trailing bits");packedCount+=j-i;chars+=s.length;return s;
 }
 function gen(i,s,path){if(end[i]-i<=threshold){const data=pack(i,end[i]);packets.push([i,end[i]]);return '(packet '+height[i]+' "'+data+'")';}const paths=[],w=book.words[trace[i]],a=w&255,d=(w>>8)+1;let j=i+1,tail=path;
   for(let k=0;k<15;k++){const x=a+k*d;if(s[0]&point(x))continue;const term=gen(j,red(s,x),[...tail,[1,x]]);j=end[j];s=blue(s,x);paths.push([x,term]);tail=[...tail,[0,x]];}
   need(j===end[i],"boundaries");let expr="(terminal "+w+")";terminals++;for(let k=paths.length-1;k>=0;k--){branches++;expr="(both "+paths[k][0]+" "+paths[k][1]+" "+expr+")";}
   if(expr.length>=region||i===0){labels.push({i,path,expr});return"part"+i;}return expr;
 }need(gen(0,seed,[])==="part0","missing conclusion");need(packedCount+terminals===trace.length,"window accounting");
 const key=xs=>xs.map(([r,x])=>String.fromCharCode(256*r+x)).join(""),map=new Map(labels.map(o=>[key(o.path),o.i])),defs=[],ns="OMA.W315FirstRed.Window.Fast.HuffmanProfile"+profile;
 for(const o of [...labels].sort((a,b)=>a.path.length-b.path.length)){let rhs;if(!o.i)rhs="boot 0x"+bm.toString(16)+" ["+reds.join(",")+"]";else{let j=o.path.length-1;while(j>=0&&!map.has(key(o.path.slice(0,j))))j--;need(j>=0,"parent missing");rhs="board"+map.get(key(o.path.slice(0,j)));for(const[r,x]of o.path.slice(j))rhs=(r?"addRed":"putBlue")+" ("+rhs+") "+x;}defs.push("private def board"+o.i+" : Board := "+rhs.replace(/\((board\d+)\)/g,"$1"));}
 const source="namespace "+ns+"\nopen OMA.W315FirstRed.Window.Fast.Compressed\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\n"+defs.join("\n")+"\n\n"+labels.map(o=>"private theorem part"+o.i+" : Dead board"+o.i+" :=\n  "+o.expr).join("\n")+"\n\ntheorem closed : OMA.W315FirstRed.ClosedState 218 (0x"+rm.toString(16)+",0x"+bm.toString(16)+") :=\n  close _ _ ["+reds.join(",")+"] (by decide +kernel) part0\nend "+ns+"\n";
 return{source,stats:{profile,nodes:trace.length,terminal,packed_nodes:packedCount,packets:packets.length,explicit_red_blue_branches:branches,explicit_terminal_progressions:terminals,base91_length:chars,opaque_parts:labels.length}};
}

function leanReader(book){return `namespace OMA.W315FirstRed.Window.Fast.Compressed
open OMA.W315FirstRed

private def nodes : Nat := 0x${book.full}
private def firstByte : Nat := 0x${book.fast}

private def finishCode : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (4095, 0)
  | fuel+1, node, tape =>
    if 4096 ≤ node then (node-4096, tape) else
    let index := 2*node+(tape &&& 1)
    let child := (nodes >>> (13*index)) &&& 8191
    finishCode fuel child (tape >>> 1)

private def readWord (tape : Nat) : Nat × Nat :=
  let code := (firstByte >>> (17*(tape &&& 255))) &&& 131071
  let node := code >>> 4
  let rest := tape >>> (code &&& 15)
  if 4096 ≤ node then (node-4096, rest) else finishCode ${book.max-8+1} node rest

private def readTape (text : String) : Nat :=
  text.toList.foldl (fun n c =>
    let v := c.toNat
    let digit := (v-33)-(if 34<v then 1 else 0)-(if 92<v then 1 else 0)
    n*91+digit) 0

private def scanAfter (child : Board → Nat → Option Nat) (d : Nat) :
    Nat → Nat → Board → Nat → Option Nat
  | 0, _, _, tape => some tape
  | n+1, x, s, tape =>
    if s.blue.testBit x then scanAfter child d n (x+d) s tape else
    match child (addRed s x) tape with
    | none => none
    | some tailTape => scanAfter child d n (x+d) (putBlue s x) tailTape

private def compressedWalk : Nat → Board → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, s, tape =>
    let p := readWord tape
    let a := p.1 &&& 255
    let d := (p.1 >>> 8)+1
    if a+14*d<218 then scanAfter (compressedWalk fuel) d 15 a s p.2 else none

private theorem scanAfter_blue {c : Nat → Bool} (hn : ¬Goal 218 c)
    (child : Board → Nat → Option Nat)
    (hc : ∀ s i result, child s i=some result → Valid c s → False) (d n : Nat) :
    ∀ x s i result, Valid c s → (∀ t<n, x+t*d<218) →
      scanAfter child d n x s i=some result → ∀ t<n, c (x+t*d)=false := by
  induction n with
  | zero => intro x s i result hs bound h t ht; omega
  | succ n ih =>
    intro x s i result hs bound h
    have hx : x<218 := by simpa using bound 0 (by omega)
    have tailBound : ∀ t<n, x+d+t*d<218 := by
      intro t ht
      have h1 := bound (t+1) (by omega)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    have finish (bx : c x=false) (tail : ∀ t<n, c (x+d+t*d)=false) :
        ∀ t<n+1, c (x+t*d)=false := by
      intro t ht
      cases t with
      | zero => simpa using bx
      | succ t =>
        simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using tail t (by omega)
    by_cases hb : s.blue.testBit x=true
    · rw [scanAfter, if_pos hb] at h
      exact finish (hs.blue x hx hb) (ih (x+d) s i result hs tailBound h)
    · rw [scanAfter, if_neg hb] at h
      cases child_eq : child (addRed s x) i with
      | none =>
        rw [child_eq] at h
        cases h
      | some tailTape =>
        rw [child_eq] at h
        have bx : c x=false := by
          cases rx : c x with
          | false => rfl
          | true => exact False.elim (hc _ _ tailTape child_eq (addRed_valid hn hs hx rx))
        exact finish bx (ih (x+d) _ tailTape result (putBlue_valid hs bx) tailBound h)

private theorem compressedWalk_sound {c : Nat → Bool} (hn : ¬Goal 218 c) :
    ∀ fuel s tape result, compressedWalk fuel s tape=some result → Valid c s → False := by
  intro fuel
  induction fuel with
  | zero => intro s tape result h; cases h
  | succ fuel ih =>
    intro s tape result h hs
    let a := (readWord tape).1 &&& 255
    let d := ((readWord tape).1 >>> 8)+1
    change (if a+14*d<218 then scanAfter (compressedWalk fuel) d 15 a s (readWord tape).2 else none)=some result at h
    by_cases ok : a+14*d<218
    · rw [if_pos ok] at h
      have bound (t : Nat) (ht : t<15) : a+t*d<218 := by
        have m := Nat.mul_le_mul_right d (by omega : t≤14)
        omega
      obtain ⟨t,red⟩ := forbidden_blue_clause hn (by dsimp [d]; omega : 0<d) ok
      have blue := scanAfter_blue hn _ ih d 15 a s (readWord tape).2 result hs bound h t.val t.isLt
      simp [red] at blue
    · rw [if_neg ok] at h
      cases h

theorem packet (fuel : Nat) (text : String) {s : Board}
    (h : (compressedWalk fuel s (readTape text)).isSome=true := by decide +kernel) : Dead s := by
  intro c hn hs
  cases hsearch : compressedWalk fuel s (readTape text) with
  | none =>
    rw [hsearch] at h
    contradiction
  | some tailTape =>
    exact compressedWalk_sound hn fuel s (readTape text) tailTape hsearch hs

theorem terminal (w : Nat) {s : Board}
    (h : (walk (packedWord w) 1 s 0).1=true := by decide +kernel) : Dead s :=
  check 1 w h

theorem both (x : Nat) {s : Board} (red : Dead (addRed s x)) (blue : Dead (putBlue s x))
    (hx : x<218 := by decide) : Dead s :=
  branch x hx red blue
end OMA.W315FirstRed.Window.Fast.Compressed
`;}

function assemble(pairSource,roleFile,modules,reader){const beg=pairSource.indexOf("namespace OMA.W315FirstRed.Window.Fast.P80FastCompact"),tail=pairSource.indexOf("namespace OMA.GreenP110Replay\ntheorem bit_singleton",beg);if(beg<0||tail<0)throw Error("unaligned existing source");const core=pairSource.slice(0,beg).replace("Two endpoint profiles","Three terminal endpoint profiles").replace("the cases with red 80 or blue 82 have a forbidden progression.","all possibilities for sites 80 and 82 have a forbidden progression."),mask=pairSource.slice(tail,pairSource.indexOf("def red4 :",tail)),start=roleFile.indexOf("def red4 :"),stop=roleFile.indexOf("theorem from_closed "),args="c e108 e110 e97 e103 e109 e217 "+Array.from({length:12},(_,i)=>"(hblue ⟨"+i+", by decide⟩)").join(" ");if(start<0||stop<start)throw Error("missing original three cases");return core+reader+"\n"+modules.map(module=>module.source).join("\n")+"\n"+mask+roleFile.slice(start,stop)+`
/-- Both endpoint cells are unrestricted after the twelve preceding even sites are blue. -/
theorem terminal_profiles (c : Nat → Bool)
    (e108 : c 108 = true) (e110 : c 110 = true)
    (e97 : c 97 = false) (e103 : c 103 = false) (e109 : c 109 = false) (e217 : c 217 = false)
    (hblue : ∀ j : Fin 12, c (56 + 2 * j.val) = false) : Goal 218 c := by
  cases h80 : c 80 with
  | true =>
    exact goal4 OMA.W315FirstRed.Window.Fast.HuffmanProfile12.closed ${args} h80
  | false =>
    cases h82 : c 82 with
    | true =>
      exact goal5 OMA.W315FirstRed.Window.Fast.HuffmanProfile13.closed ${args} h80 h82
    | false =>
      exact goal6 OMA.W315FirstRed.Window.Fast.HuffmanProfile14.closed ${args} h80 h82

#print axioms OMA.W315FirstRed.SourceH3.terminal_profiles
end OMA.W315FirstRed.SourceH3
`;}

function auditPrintedProfile(source,book){
 const demand=(b,w)=>{if(!b)throw Error(w)},point=x=>1n<<BigInt(x),boards=new Map(),terms=new Map(),checked=new Set(),stack=new Set(),alphabet=Array.from({length:93},(_,i)=>String.fromCharCode(33+i)).filter(x=>x!=='"'&&x!=="\\").join("");
 const plusBlue=(s,x)=>({red:s.red,blue:s.blue|point(x)});
 function plusRed(s,x){let b=s.blue;for(const y of s.red)if(y!==x){const a=2*x-y,c=2*y-x,h=x+y;if(a>=0&&a<218)b|=point(a);if(c>=0&&c<218)b|=point(c);if(h%2===0)b|=point(h/2);}return{red:s.red.includes(x)?s.red:[...s.red,x].sort((a,b)=>a-b),blue:b};}
 function tokenize(s){const t=s.match(/"[^"]*"|0x[0-9a-f]+|[A-Za-z][A-Za-z_0-9]*|\d+|[\[\](),]/g)||[];demand(t.join("")===s.replace(/"[^"]*"|\s+/g,x=>x[0]==='"'?x:""),"unparsed syntax");return t;}
 for(const m of source.matchAll(/^private def board(\d+) : Board := (.+)$/gm)){
  const t=tokenize(m[2]);let i=0;
  function term(){const h=t[i++];if(h==="("){const s=term();demand(t[i++]===")","state group");return s;}
    if(h==="addRed"||h==="putBlue"){const s=term(),x=Number(t[i++]);demand(x>=0&&x<218,"out-of-board branch");return h==="addRed"?plusRed(s,x):plusBlue(s,x);}
    if(h==="boot"){const blue=BigInt(t[i++]);demand(t[i++]==="[","seed");const xs=[];while(t[i]!=="]"){xs.push(Number(t[i++]));if(t[i]!==",")break;i++;}demand(t[i++]==="]","seed marks");return xs.reduceRight((s,x)=>plusRed(s,x),{red:[],blue});}
    const b=boards.get(Number((/^board(\d+)$/.exec(h)||[])[1]));demand(b,"unbound preceding board "+h);return b;
  }const s=term();demand(i===t.length&&!boards.has(+m[1]),"incomplete board");boards.set(+m[1],s);
 }
 for(const m of source.matchAll(/^private theorem part(\d+) : Dead board(\d+) :=\n  (.+)$/gm)){
  demand(m[1]===m[2]&&boards.has(+m[1])&&!terms.has(+m[1]),"theorem type binding");const t=tokenize(m[3]);let i=0;
  function term(){const h=t[i++];if(h==="("){const e=term();demand(t[i++]===")","term group");return e;}
    if(h==="both")return{tag:h,x:Number(t[i++]),l:term(),r:term()};if(h==="terminal")return{tag:h,w:Number(t[i++])};
    if(h==="packet"){const depth=Number(t[i++]),lit=t[i++];demand(lit.startsWith('"')&&lit.endsWith('"'),"nonliteral packet");return{tag:h,depth,lit:lit.slice(1,-1)};}
    const z=/^part(\d+)$/.exec(h);demand(z,"bad part reference");return{tag:"part",n:Number(z[1])};
  }const e=term();demand(i===t.length,"extra term");terms.set(+m[1],e);
 }
 let packets=0,windows=0,branches=0,terminal=0;
 function walk(s,fuel,t){demand(fuel>0,"exhausted compressed check");let n=0,len=0;while(n<4096){demand(++len<=book.max,"bad prefix");n=book.nodes[n][Number(t&1n)];t>>=1n;}const w=n-4096,a=w&255,d=(w>>8)+1;demand(a+14*d<218,"ineligible window");windows++;
   for(let k=0;k<15;k++){const x=a+k*d;if(s.blue&point(x))continue;t=walk(plusRed(s,x),fuel-1,t);s=plusBlue(s,x);}return t;
 }
 function find(n,s){demand(!stack.has(n)&&terms.has(n),"circular or unknown theorem");const b=boards.get(n);demand(b.blue===s.blue&&String(b.red)===String(s.red),"semantic state mismatch "+n);if(checked.has(n))return;stack.add(n);evalOne(terms.get(n),s);stack.delete(n);checked.add(n);}
 function evalOne(e,s){if(e.tag==="part"){find(e.n,s);return;}if(e.tag==="both"){branches++;evalOne(e.l,plusRed(s,e.x));evalOne(e.r,plusBlue(s,e.x));return;}if(e.tag==="terminal"){const a=e.w&255,d=(e.w>>8)+1;demand(a+14*d<218,"invalid terminal");for(let i=0;i<15;i++)demand((s.blue&point(a+i*d))!==0n,"terminal has open site");terminal++;return;}
  packets++;let t=0n;for(const c of e.lit){const x=alphabet.indexOf(c);demand(x>=0,"invalid alphabet");t=91n*t+BigInt(x);}demand(walk(s,e.depth,t)===0n,"unconsumed tape");
 }
 find(0,boards.get(0));demand(checked.size===terms.size&&boards.size===terms.size,"unused proof objects");
 return {actual_lean_declarations:checked.size,explicit_branches:branches,literal_packets:packets,packed_windows:windows,explicit_terminal_windows:terminal,total_windows:windows+terminal};
}
async function main(){
  const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process");
  const [pair,priorArchive,output,manifestFile]=process.argv.slice(2);
  if(!manifestFile)throw Error("Usage: node render.cjs TWO_PROFILE_SOURCE ORIGINAL_PROFILE14_ARCHIVE OUTPUT MANIFEST");
  const manifest=JSON.parse(fs.readFileSync(manifestFile,"utf8")),hash=b=>crypto.createHash("sha256").update(b).digest("hex");
  const prior=fs.readFileSync(pair),archive=fs.readFileSync(priorArchive);
  if(hash(prior)!=="c0da0a85733e554d22abf7468828cf005b26a2837a694d4a11eb3a9ca213d65b"||
     hash(archive)!=="9e74e98b3eb011c67db97203b863879eed16c3328f4cc1a7ba6e62b2f982ae51")throw Error("Original sources differ");
  const role=cp.execFileSync("tar",["-xOzf",path.resolve(priorArchive),"SeedRole3.lean"],{encoding:"utf8"});
  const profiles=[12,13,14], traces=[];
  for(const p of profiles){
    const {out,terminal}=await certifiedTrace(p),bytes=Buffer.alloc(2*out.length);
    for(let i=0;i<out.length;i++)bytes.writeUInt16LE(out[i],2*i);
    const spec=manifest.profiles[String(p)];
    if(hash(bytes)!==spec.trace_sha256||out.length!==spec.nodes||terminal!==spec.terminal)throw Error("Original tree fingerprint "+p);
    traces.push(out);
  }
  const book=dictionary(traces),parts=[];
  for(let i=0;i<profiles.length;i++){
    const p=profiles[i],r=renderer(p,traces[i],book,manifest.max_ground_nodes,manifest.opaque_region_characters);
    const check=auditPrintedProfile(r.source,book);
    const expected=manifest.profiles[String(p)].printed_scope;
    if(JSON.stringify(check)!==JSON.stringify(expected))throw Error("Independent source replay differs "+p);
    console.log(JSON.stringify({profile:p,...check}));
    parts.push(r);
  }
  const all=Buffer.from(assemble(prior.toString("utf8"),role,parts,leanReader(book)).replace("prelude\n","prelude\nimport Init\n"),"utf8");
  if(all.length!==manifest.source_bytes||hash(all)!==manifest.source_sha256||all.length>524288)throw Error("Full Lean source differs");
  fs.writeFileSync(output,all);
  console.log(JSON.stringify({bytes:all.length,sha256:hash(all),windows:traces.reduce((n,t)=>n+t.length,0)}));
}
if(typeof module!=="undefined"){
  module.exports={certifiedTrace,dictionary,renderer,leanReader,assemble,auditPrintedProfile};
  if(require.main===module)main().catch(error=>{console.error(error);process.exitCode=1;});
}
