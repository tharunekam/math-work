"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
function makeDirectGreenSource(srcs,parent) {
 const rootNs="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1",localNs="OMA.W315P110Partition",parentTarget="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4";
 const directIntro=parent.replaceAll(rootNs,localNs);
 const common=srcs[0].slice(srcs[0].indexOf("namespace OMA.W315FirstRed"),srcs[0].indexOf("private def scalarCollect "));
 const arithmetic=`
private def spreadStages (gap : Nat) : List (Nat × Nat) :=
  [128,64,32,16,8,4,2,1].map fun k =>
    ((gap-1)*k, ((1 <<< k)-1) * (((1 <<< (gap*256))-1) / ((1 <<< (gap*k))-1)))

private def spreadBoard (st : List (Nat × Nat)) (x : Nat) : Nat :=
  st.foldl (fun a p => (a ||| (a <<< p.1)) &&& p.2) x

private def compactBoard (st : List (Nat × Nat)) (x : Nat) : Nat :=
  (st.reverse.foldl (fun a p => (a &&& p.2) ||| ((a &&& p.2) >>> p.1)) x) &&& low 218

private def reverseBoard (x : Nat) : Nat :=
  ([1,2,4,8,16,32,64,128].foldl (fun a k =>
    let m := ((1 <<< 256)-1) / ((1 <<< k)+1)
    ((a >>> k) &&& m) ||| ((a &&& m) <<< k)) x) >>> 38

private def fieldMarks : Nat := ((1 <<< (24*218))-1) / ((1 <<< 24)-1)

private def blueWindows : List (Nat × Nat × Nat) :=
  (List.range 15).map fun i =>
    let d := i+1
    let g := ((1 <<< (24*15*d))-1) / ((1 <<< (24*d))-1)
    (g, 24*14*d, fieldMarks &&& ((1 <<< (24*(218-14*d)))-1))

private def blueField (r b : Nat) (total : Nat) (win : Nat × Nat × Nat) : Nat :=
  let g := win.1
  let n := win.2.1
  let rc := (r*g) >>> n
  let bc := (b*g) >>> n
  let dead := (rc ||| (rc >>> 1) ||| (rc >>> 2) ||| (rc >>> 3)) &&& fieldMarks
  let alive := win.2.2 &&& (fieldMarks ^^^ dead)
  let h0 := bc &&& fieldMarks
  let h1 := (bc >>> 1) &&& fieldMarks
  let h2 := (bc >>> 2) &&& fieldMarks
  let h3 := (bc >>> 3) &&& fieldMarks
  let l0 := fieldMarks ^^^ h0
  let l1 := fieldMarks ^^^ h1
  let l2 := fieldMarks ^^^ h2
  let lo := alive &&& h0 &&& h1 &&& h2 &&& (fieldMarks ^^^ h3)
  let hi := alive &&& h3
  let z0 := hi &&& l2 &&& l1
  let z1 := hi &&& l2 &&& h1
  let z2 := hi &&& h2 &&& l1
  let z3 := hi &&& h2 &&& h1
  let weights := lo ||| ((z0 &&& l0) <<< 2) ||| ((z0 &&& h0) <<< 4) |||
    ((z1 &&& l0) <<< 6) ||| ((z1 &&& h0) <<< 8) ||| ((z2 &&& l0) <<< 10) |||
    ((z2 &&& h0) <<< 12) ||| ((z3 &&& l0) <<< 14) ||| ((z3 &&& h0) <<< 16)
  total + weights*g

private def redSites : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, m =>
    if m = 0 then []
    else
      let rest := m &&& (m-1)
      (m-rest).log2 :: redSites k rest

private def redField (even odd rev twice : Nat) (total x : Nat) : Nat :=
  let mid := if x%2 = 1 then odd <<< (24*(x/2+1)) else even <<< (24*(x/2))
  let right := if 2*x < 217 then rev >>> (24*(217-2*x)) else rev <<< (24*(2*x-217))
  total + mid + right + (twice >>> (24*x))

private def scorePoint (s : Nat × Nat) : Nat :=
  let r := s.1
  let b := s.2
  let u := (low 218) ^^^ (r ||| b)
  let st2 := spreadStages 2
  let st24 := spreadStages 24
  let even := spreadBoard st24 (compactBoard st2 u)
  let odd := spreadBoard st24 (compactBoard st2 (u >>> 1))
  let rev := spreadBoard st24 (reverseBoard u)
  let twice := spreadBoard (spreadStages 48) u
  let rs := (redSites 218 r).foldl (redField even odd rev twice) 0
  let bs := blueWindows.foldl (blueField (spreadBoard st24 r) (spreadBoard st24 b)) 0
  let mask := (1 <<< 24)-1
  let choose (pair : Nat × Nat) (x : Nat) :=
    if u.testBit x then
      let a := 4 + ((rs >>> (24*x)) &&& mask)
      let v := a*a*(10+((bs >>> (24*x)) &&& mask))
      if pair.2 < v then (x,v) else pair
    else pair
  ((List.range 218).foldl choose (0,0)).1

private def tapeDigit (c : Char) : Nat :=
  let n := c.toNat
  if 97 ≤ n then n-71
  else if 65 ≤ n then n-65
  else if 48 ≤ n then n+4
  else if n = 43 then 62 else 63

private def shapeCode (s : String) : Nat :=
  s.toList.foldl (fun n c => (n <<< 6) + tapeDigit c) 0

private def inferredTree : Nat → Nat → (Nat × Nat) → Bool × Nat
  | 0, code, _ => (false, code)
  | k+1, code, s =>
    if code.testBit 0 then
      let p := scorePoint (cutRounds 218 (clipped s))
      let bit := 1 <<< p
      let a := inferredTree k (code >>> 1) (s.1 ||| bit, s.2)
      let b := inferredTree k a.2 (s.1, s.2 ||| bit)
      (a.1 && b.1, b.2)
    else (scalar 6 s, code >>> 1)

private theorem inferredTree_sound : ∀ (k code : Nat) (s : Nat × Nat),
    (inferredTree k code s).1 = true → ClosedState 218 s
  | 0, _, _, h => by simp [inferredTree] at h
  | k+1, code, s, h => by
    by_cases ht : code.testBit 0 = true
    · simp only [inferredTree, if_pos ht] at h
      have pair := Bool.and_eq_true_iff.mp h
      exact br _ (inferredTree_sound k _ _ pair.1) (inferredTree_sound k _ _ pair.2)
    · simp only [inferredTree, if_neg ht] at h
      exact scalar_sound 6 s h

private theorem checkedShape (k : Nat) (code : String) {s : Nat × Nat}
    (h : (inferredTree k (shapeCode code) s).1 = true := by decide +kernel) :
    ClosedState 218 s := inferredTree_sound k _ s h
`;
 let out=directIntro+"\n"+common+arithmetic+"\n";const meta=[],alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function encode(n){let s="";while(n){s=alphabet[Number(n&63n)]+s;n>>=6n;}return s||"A";}
 for(const [j,src]of srcs.entries()){
 let spec=src.slice(src.indexOf("def red0 : Nat"),src.indexOf("end OMA.W315FirstRed"));
 let n=0;spec=spec.replace(/set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\nprivate theorem (segment[0-9]+_[0-9]+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\s*\(chunk (\d+) (0x[0-9a-f]+|[0-9]+)\)/g,(_,name,red,blue,f,t)=>{
 const sites=[],flags=[];let bits=BigInt(t),depth=0,lc=0;function walk(z,l){if(!z)throw Error("outer");if(bits&1n){let p=Number(bits>>1n&255n);bits>>=9n;flags.push(1);sites.push(p);walk(z-1,l+1);walk(z-1,l+1);return;}let h=Number(bits>>4n&31n)+1,w=Number(bits>>9n&2047n);bits>>=20n;let c=bits&((1n<<BigInt(w))-1n);bits>>=BigInt(w);function local(k,j){if(k&&c&1n){let p=Number(c>>1n&255n);c>>=9n;sites.push(p);flags.push(1);local(k-1,j+1);local(k-1,j+1);return;}if(k)c>>=1n;flags.push(0);depth=Math.max(depth,j+1);lc++;}local(h,l);if(c)throw Error("trailing local");}walk(+f,0);if(bits||flags.length!==2*lc-1)throw Error("shape");let code=0n;for(let i=flags.length-1;i>=0;i--)code=(code<<1n)|BigInt(flags[i]);const text=encode(code),decode=[...text].reduce((v,c)=>(v<<6n)+BigInt(alphabet.indexOf(c)),0n);if(code!==decode)throw Error("roundtrip");let q=decode,used=0;function replay(k){if(!k)throw Error("depth");const b=Number(q&1n);q>>=1n;if(b!==flags[used++])throw Error("shape mismatch");if(b){replay(k-1);replay(k-1);}}replay(depth);if(q||used!==flags.length)throw Error("end");n++;meta.push({file:j+1,name,leaves:lc,depth,sites:sites.length,encoded:text.length});return `private theorem ${name} : ClosedState 218 (${red},${blue}) :=\n  checkedShape ${depth} "${text}"`;});
 if(!n||spec.includes("(chunk "))throw Error("unconverted");spec=spec.replaceAll(/segment(\d+)_(\d+)/g,"s$1_$2");let final=src.slice(src.indexOf("theorem OMA.solution :")).replace("theorem OMA.solution :",`private theorem proof${j+1} :`).replaceAll(rootNs,localNs).replaceAll("OMA.W315FirstRed.goal","OMA.W315FirstRed.P"+(j+1)+".goal");
 out+=`namespace P${j+1}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n${spec}\nend P${j+1}\n${final}\n`;
 }
 out+=`end OMA.W315FirstRed\n\ntheorem OMA.solution : ${parentTarget} :=\n  ${localNs}.main OMA.W315FirstRed.proof1 OMA.W315FirstRed.proof2\n    OMA.W315FirstRed.proof3 OMA.W315FirstRed.proof4\n`;
 return {source:out,arithmetic,meta};
}
function makeGreenPackedSelector(){
 const N=218,W=24,M=(1n<<218n)-1n,ones=Array.from({length:N},(_,i)=>1n<<BigInt(W*i)).reduce((a,b)=>a|b,0n),ms=(1n<<24n)-1n;
 function stages(gap){let masks=[];for(let k=128;k;k>>=1){let t=0n;for(let j=0;j<218;j++)t|=1n<<BigInt(gap*(j-j%k)+j%k);masks.push([BigInt((gap-1)*k),t]);}return masks;}
 const e2=stages(2),e24=stages(24),e48=stages(48),rev=Array.from({length:8},(_,i)=>{let step=2**i,mask=0n;for(let j=0;j<256;j++)if(!(j&step))mask|=1n<<BigInt(j);return[BigInt(step),mask];});
 function spread(x,s){let a=x;for(const[d,m]of s)a=(a|a<<d)&m;return a;}
 function compact(x,s){for(let j=s.length-1;j>=0;j--){let [d,mask]=s[j];x=(x&mask)|((x&mask)>>d);}return x&M;}
 function reverse(x){for(const[d,m]of rev)x=((x>>d)&m)|((x&m)<<d);return x>>38n;}
 const geom=Array.from({length:15},(_,i)=>{const d=i+1,db=BigInt(d*W);let g=0n;for(let k=0n;k<15n;k++)g|=1n<<(db*k);return {d,db,g,top:14n*db,valid:ones&((1n<<(24n*BigInt(N-14*d)))-1n)};});
 function fields(r,b){const u=M^(r|b),R=spread(r,e24),B=spread(b,e24),ev=spread(compact(u,e2),e24),od=spread(compact(u>>1n,e2),e24),rv=spread(reverse(u),e24),tw=spread(u,e48),rvAt=z=>z<0?rv>>BigInt(-24*z):rv<<BigInt(24*z);
 let red=0n;
 let rr=r;while(rr){const next=rr&(rr-1n),pt=rr^next,pos=pt.toString(2).length-1;rr=next;const k=pos>>1;red+=((pos&1)?od<<BigInt(24*(k+1)):ev<<BigInt(24*k))+rvAt(2*pos-217)+(tw>>BigInt(24*pos));}
 let blue=0n;
 for(const {g,top,valid}of geom){const rc=(R*g)>>top,bc=(B*g)>>top;
 const alive=valid&~(rc|rc>>1n|rc>>2n|rc>>3n);
 const h0=bc&ones,h1=(bc>>1n)&ones,h2=(bc>>2n)&ones,h3=(bc>>3n)&ones;
 const low0=ones^h0,low1=ones^h1,low2=ones^h2,low3=ones^h3;let a=(alive&h0&h1&h2&low3);
 const hi=alive&h3;const z0=hi&low2&low1,z1=hi&low2&h1,z2=hi&h2&low1,z3=hi&h2&h1;
 a|=(z0&low0)<<2n|(z0&h0)<<4n|(z1&low0)<<6n|(z1&h0)<<8n|(z2&low0)<<10n|(z2&h0)<<12n|(z3&low0)<<14n|(z3&h0)<<16n;
 blue+=a*g;
 }return{red,blue,u};}
 function pick(r,b){let {red,blue,u}=fields(r,b),best=0,peak=0n;for(let p=0;p<218;p++){if(u&1n){let rs=4n+(red&ms),v=rs*rs*(10n+(blue&ms));if(v>peak){best=p;peak=v;}}red>>=24n;blue>>=24n;u>>=1n;}return best;}
 return{stages,e2,e24,e48,rev,geom,spread,compact,reverse,ones,ms,fields,pick};
}
function analyzeGreenDecisionRanks(sources,modulus,offset,keepResiduals){
 const windows=[],inc=Array.from({length:218},()=>[]),sums=[];
 for(let d=1;14*d<218;d++)for(let a=0;a+14*d<218;a++){let w=Array.from({length:15},(_,i)=>a+i*d),j=windows.length;for(const i of w)inc[i].push(j);windows.push(w);sums.push(w.reduce((x,y)=>x+y,0));}
 const col=new Int8Array(218),nred=new Uint8Array(windows.length),nblue=new Uint8Array(windows.length),sumBlue=new Int16Array(windows.length),trail=[],reds=[],W=new Uint32Array(218),score=new Float64Array(218),ranks=[],freq=Array(220).fill(0),byLeaf={},topology=[],ids=[],reeval=[];let closed=0,forced=0,roots=0,total=0,live=0,n=0,hash=2166136261;
 function assign(i,c){if(i<0||i>=218)return true;if(col[i])return col[i]===c;let q=[i*c+(c<0?-1:1)*1];for(let j=0;j<q.length;j++){const v=q[j],x=Math.abs(v)-1,z=v>0?1:-1;if(x<0||x>=218)throw Error("bad enqueue");if(col[x]){if(col[x]!==z)return false;continue;}col[x]=z;trail.push(x);if(z===1){for(const w of inc[x])nred[w]++;for(const y of reds){let a=2*x-y,b=2*y-x;if(a>=0&&a<218)q.push(-a-1);if(b>=0&&b<218)q.push(-b-1);if(!((x+y)&1))q.push(-(x+y)/2-1);}reds.push(x);}else{let bad=false;for(const j of inc[x]){let k=++nblue[j];sumBlue[j]+=x;if(nred[j])continue;if(k===14)q.push(sums[j]-sumBlue[j]+1);else if(k===15)bad=true;}if(bad)return false;}}return true;}
 function undo(t){while(trail.length>t){const x=trail.pop(),c=col[x];col[x]=0;if(c===1){if(reds.pop()!==x)throw Error("undo");for(const w of inc[x])nred[w]--;}else for(const w of inc[x]){nblue[w]--;sumBlue[w]-=x;}}}
 function getRank(x){if(col[x])return 218;W.fill(0);for(let j=0;j<windows.length;j++){if(nred[j]||nblue[j]<7)continue;const w=1<<(2*(nblue[j]-7));for(const y of windows[j])W[y]+=w;}
 for(let y=0;y<218;y++)if(!col[y]){let rs=4;for(const z of reds){const a=2*y-z,b=2*z-y;rs+=Number(a>=0&&a<218&&!col[a])+Number(b>=0&&b<218&&!col[b])+Number((y+z)%2===0&&!col[(y+z)/2]);}score[y]=rs*rs*(10+W[y]);}
 let r=0;for(let y=0;y<218;y++)if(!col[y]&&(score[y]>score[x]||score[y]===score[x]&&y<x))r++;return r;}
 for(const [li,src] of sources.entries())for(const m of src.matchAll(/private theorem (segment[0-9]+_[0-9]+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\s*\(chunk (\d+) (0x[0-9a-f]+|[0-9]+)\)/g)){if(n++%modulus!==offset)continue;const r=BigInt(m[2]),b=BigInt(m[3]);let ok=true;for(let p=0;p<218&&ok;p++){const p1=1n<<BigInt(p);if(r&p1)ok=assign(p,1);if(b&p1&&ok)ok=assign(p,-1);}let tape=BigInt(m[5]);roots++;let leafCount=0;const hist=Array(220).fill(0);
 function branch(p,w,good){const k=good?getRank(p):219;freq[k]++;hist[k]++;if(k===219)closed++;else if(k===218)forced++;else live++;total++;hash=Math.imul(hash^k,16777619)>>>0;if(keepResiduals){ranks.push(k);ids.push(p);}const t=trail.length;w(good&&assign(p,1));undo(t);w(good&&assign(p,-1));undo(t);}
 function frame(f,good){if(!f)throw Error("fuel");if(tape&1n){let p=Number(tape>>1n&255n);tape>>=9n;branch(p,x=>frame(f-1,x),good);return;}const h=Number(tape>>4n&31n)+1,w=Number(tape>>9n&2047n);tape>>=20n;let c=tape&((1n<<BigInt(w))-1n);tape>>=BigInt(w);function local(k,good){if(!k){leafCount++;return;}if(!(c&1n)){c>>=1n;leafCount++;return;}let p=Number(c>>1n&255n);c>>=9n;branch(p,x=>local(k-1,x),good);}local(h,good);if(c)throw Error("trailing local");}
 frame(+m[4],ok);if(tape)throw Error("trailing packet");undo(0);byLeaf["H"+(li+1)+"/"+m[1]]={leaves:leafCount,total:hist.reduce((s,x)=>s+x,0),primary:hist[0],top4:hist.slice(0,4).reduce((s,x)=>s+x,0),forced:hist[218],clashed:hist[219]};}
 return{roots,total,live,closed,forced,freq,hash,byLeaf,ranks:keepResiduals?ranks:undefined,sites:keepResiduals?ids:undefined};
}
const packedRanks=function analyzeGreenDecisionRanks(sources,modulus,offset,keepResiduals){
 const packed=makeGreenPackedSelector(),one=Array.from({length:218},(_,i)=>1n<<BigInt(i));let Rmask=0n,Bmask=0n; const windows=[],inc=Array.from({length:218},()=>[]),sums=[];
 for(let d=1;14*d<218;d++)for(let a=0;a+14*d<218;a++){let w=Array.from({length:15},(_,i)=>a+i*d),j=windows.length;for(const i of w)inc[i].push(j);windows.push(w);sums.push(w.reduce((x,y)=>x+y,0));}
 const col=new Int8Array(218),nred=new Uint8Array(windows.length),nblue=new Uint8Array(windows.length),sumBlue=new Int16Array(windows.length),trail=[],reds=[],W=new Uint32Array(218),score=new Float64Array(218),ranks=[],freq=Array(220).fill(0),byLeaf={},topology=[],ids=[],reeval=[];let closed=0,forced=0,roots=0,total=0,live=0,n=0,hash=2166136261;
 function assign(i,c){if(i<0||i>=218)return true;if(col[i])return col[i]===c;let q=[i*c+(c<0?-1:1)*1];for(let j=0;j<q.length;j++){const v=q[j],x=Math.abs(v)-1,z=v>0?1:-1;if(x<0||x>=218)throw Error("bad enqueue");if(col[x]){if(col[x]!==z)return false;continue;}col[x]=z;if(z===1)Rmask|=one[x];else Bmask|=one[x];trail.push(x);if(z===1){for(const w of inc[x])nred[w]++;for(const y of reds){let a=2*x-y,b=2*y-x;if(a>=0&&a<218)q.push(-a-1);if(b>=0&&b<218)q.push(-b-1);if(!((x+y)&1))q.push(-(x+y)/2-1);}reds.push(x);}else{let bad=false;for(const j of inc[x]){let k=++nblue[j];sumBlue[j]+=x;if(nred[j])continue;if(k===14)q.push(sums[j]-sumBlue[j]+1);else if(k===15)bad=true;}if(bad)return false;}}return true;}
 function undo(t){while(trail.length>t){const x=trail.pop(),c=col[x];col[x]=0;if(c===1)Rmask^=one[x];else Bmask^=one[x];if(c===1){if(reds.pop()!==x)throw Error("undo");for(const w of inc[x])nred[w]--;}else for(const w of inc[x]){nblue[w]--;sumBlue[w]-=x;}}}
 function getRank(x){return col[x]?218:packed.pick(Rmask,Bmask)===x?0:1;}
 for(const [li,src] of sources.entries())for(const m of src.matchAll(/private theorem (segment[0-9]+_[0-9]+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\s*\(chunk (\d+) (0x[0-9a-f]+|[0-9]+)\)/g)){if(n++%modulus!==offset)continue;const r=BigInt(m[2]),b=BigInt(m[3]);let ok=true;for(let p=0;p<218&&ok;p++){const p1=1n<<BigInt(p);if(r&p1)ok=assign(p,1);if(b&p1&&ok)ok=assign(p,-1);}let tape=BigInt(m[5]);roots++;let leafCount=0;const hist=Array(220).fill(0);
 function branch(p,w,good){const k=good?getRank(p):219;freq[k]++;hist[k]++;if(k===219)closed++;else if(k===218)forced++;else live++;total++;hash=Math.imul(hash^k,16777619)>>>0;if(keepResiduals){ranks.push(k);ids.push(p);}const t=trail.length;w(good&&assign(p,1));undo(t);w(good&&assign(p,-1));undo(t);}
 function frame(f,good){if(!f)throw Error("fuel");if(tape&1n){let p=Number(tape>>1n&255n);tape>>=9n;branch(p,x=>frame(f-1,x),good);return;}const h=Number(tape>>4n&31n)+1,w=Number(tape>>9n&2047n);tape>>=20n;let c=tape&((1n<<BigInt(w))-1n);tape>>=BigInt(w);function local(k,good){if(!k){leafCount++;return;}if(!(c&1n)){c>>=1n;leafCount++;return;}let p=Number(c>>1n&255n);c>>=9n;branch(p,x=>local(k-1,x),good);}local(h,good);if(c)throw Error("trailing local");}
 frame(+m[4],ok);if(tape)throw Error("trailing packet");undo(0);byLeaf["H"+(li+1)+"/"+m[1]]={leaves:leafCount,total:hist.reduce((s,x)=>s+x,0),primary:hist[0],top4:hist.slice(0,4).reduce((s,x)=>s+x,0),forced:hist[218],clashed:hist[219]};}
 return{roots,total,live,closed,forced,freq,hash,byLeaf,ranks:keepResiduals?ranks:undefined,sites:keepResiduals?ids:undefined};
};
const pins=JSON.parse(fs.readFileSync(path.join(__dirname,"source.json"),"utf8"));
const worker=process.argv[2];if(!worker)throw Error("Pass the worker directory as the first argument");
const sha=(t)=>crypto.createHash("sha256").update(t).digest("hex");
const get=(row)=>{const bytes=fs.readFileSync(path.join(worker,row.path));if(sha(bytes)!==row.sha256)throw Error("Wrong input "+row.path);return bytes.toString("utf8");};
const srcs=pins.original_case_inputs.map(get),parent=get(pins.original_endpoint),out=makeDirectGreenSource(srcs,parent);if(sha(out.source)!==pins.source.sha256||Buffer.byteLength(out.source)!==pins.source.bytes||out.meta.length!==pins.packets)throw Error("Direct source mismatch");const exported=fs.readFileSync(path.join(__dirname,pins.upstream_file));if(sha(exported)!==pins.source.sha256)throw Error("Archived direct source mismatch");console.log(JSON.stringify({source:pins.source,packets:out.meta.length,sites:pins.expected_branch_sites,leaves:pins.leaves}));
if(process.argv.includes("--ranks"))for(const [name,fn] of [["ordinary",analyzeGreenDecisionRanks],["packed",packedRanks]]){let total=0,matching=0,roots=0;for(let i=0;i<24;i++){const q=fn(srcs,24,i,false);total+=q.total;matching+=q.freq[0];roots+=q.roots;}if(total!==pins.expected_branch_sites||total!==matching||roots!==pins.packets)throw Error("Mismatch in "+name+" replay");console.log(JSON.stringify({name,roots,total,matching}));}
