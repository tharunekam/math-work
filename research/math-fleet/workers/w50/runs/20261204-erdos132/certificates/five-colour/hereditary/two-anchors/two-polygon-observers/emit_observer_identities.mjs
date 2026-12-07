// Integer polynomials, low degree first. Primitive Euclidean remainders preserve their roots.
const abs=n=>n<0n?-n:n;
function cgcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r;}return a;}
function P(a){a=a.map(BigInt);while(a.length&&a.at(-1)===0n)a.pop();return a;}
const add=(a,b)=>P(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
const sc=(a,k)=>P(a.map(x=>x*BigInt(k)));
const sub=(a,b)=>add(a,sc(b,-1));
const mul=(a,b)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return P(c);};
const sq=a=>mul(a,a);
const primitive=(a,positive=true)=>{if(!a.length)return [];let d=a.reduce(cgcd,0n);if(positive&&a.at(-1)<0n)d=-d;return a.map(x=>x/d);};
function rem(a,b){if(!b.length)throw Error("zero polynomial divisor");while(a.length>=b.length){let n=a.length-b.length,lc=a.at(-1),lead=b.at(-1);
  a=primitive(sub(sc(a,abs(lead)),[...Array(n).fill(0n),...sc(b,lc*(lead<0n?-1n:1n))]),false);}
 return a;}
function gcd(a,b){while(b.length){const c=rem(a,b);a=b;b=c;}return primitive(a);}
const der=p=>P(p.slice(1).map((c,i)=>c*BigInt(i+1)));
function divide(a,b){if(!b.length)throw Error("zero exact divisor");let q=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){let n=a.length-b.length,lc=a.at(-1),lead=b.at(-1);if(lc%lead)throw Error("nonintegral divisor");let c=lc/lead;q[n]=c;a=sub(a,[...Array(n).fill(0n),...sc(b,c)]);}if(a.length)throw Error("inexact division");return P(q);}
const radical=a=>a.length<2?a:primitive(divide(primitive(a),gcd(primitive(a),der(a))));
const key=p=>p.join(",");

// A vector certifies g = sum_i coeff[i] * input_i. All entries are plain integer polynomials.
function certify(inputs,banned) {
 const normalize=r=>{
   let d=[...r.p,...r.cs.flat()].reduce(cgcd,0n);if(!d)d=1n;
   if(r.p.length&&r.p.at(-1)<0n)d=-d;
   return {p:r.p.map(x=>x/d),cs:r.cs.map(x=>x.map(y=>y/d))};};
 const reduce=(a,b)=>{
   while(a.p.length>=b.p.length){const n=a.p.length-b.p.length, aa=a.p.at(-1),bb=b.p.at(-1);
    const mix=(x,y)=>sub(sc(x,bb),[...Array(n).fill(0n),...sc(y,aa)]);
    a=normalize({p:mix(a.p,b.p),cs:a.cs.map((x,i)=>mix(x,b.cs[i]))});}
   return a;};
 const unit=(p,j)=>normalize({p,cs:inputs.map((_,i)=>j===i?[1n]:[])});
 let g=unit(inputs[0],0),last=0,quot,den,N;
 const finish=()=>{
   if(!g.p.length)return false;const G=primitive(g.p),G0=radical(G);
   if(divide(G0,gcd(G0,banned)).length>=2)return false;
   N=Math.max(1,G.length-1);
   let T=[1n];for(let i=0;i<N;i++)T=mul(T,banned);
   // Divide T by G fraction-free, keeping den*T = quot*G + remainder.
   quot=[];den=1n;while(T.length>=G.length){let n=T.length-G.length,v=T.at(-1),lc=G.at(-1);
      den*=lc;quot=add(sc(quot,lc),[...Array(n).fill(0n),v]);
      T=sub(sc(T,lc),[...Array(n).fill(0n),...sc(G,v)]);
      const d=[den,...quot,...T].reduce(cgcd,0n);den/=d;quot=quot.map(x=>x/d);T=T.map(x=>x/d);
   }if(T.length)throw Error('supposed root support failed');
   den*=g.p.at(-1)/G.at(-1);return true;};
 while(!finish()){
   if(++last>=inputs.length)throw Error('no Bezout witness');
   let b=unit(inputs[last],last);while(b.p.length){[g,b]=[b,reduce(g,b)];}
 }
 const cert={n:N,den:den.toString(),q:quot.map(String),comb:g.cs.slice(0,last+1).map(cs=>cs.map(String))};
 // Independent coefficientwise re-evaluation uses only add and multiply.
 const comb=cert.comb.reduce((acc,cs,i)=>add(acc,mul(cs.map(BigInt),inputs[i])),[]);
 let B=[1n];for(let j=0;j<cert.n;j++)B=mul(B,banned);
 if(key(mul(quot,comb))!==key(sc(B,den))||den===0n)throw Error('invalid witness');
 return cert;
}


function square() {
 const q=P([1,0,1]),vx=P([1,0,-1]),vy=P([0,2]),zero=[],S=sc(q,4);
 const labels=[sc(q,2),sc(q,4),...[[vx,1],[vx,-1],[vy,1],[vy,-1]].map(([c,s])=>add(sc(q,2),sc(c,2*s)))];
 const H=[[q,zero],[zero,q],[sc(q,-1),zero],[zero,sc(q,-1)]],B=[[vx,vy],[sc(vy,-1),vx],[sc(vx,-1),sc(vy,-1)],[vy,sc(vx,-1)]],sites=[...H,...B];
 const full=[];let branches=0;
 for(let i=0;i<6;i++) for(let j=0;j<6;j++)for(let k=0;k<6;k++){
  ++branches;const X=sub(labels[j],labels[i]),Y=sub(add(labels[i],labels[j]),sc(labels[k],2)),R=add(sq(X),sq(Y)),off=sub(R,sq(S));
  const f=(v,l)=>sub(sub(add(R,sq(S)),sc(add(mul(X,v[0]),mul(Y,v[1])),8)),sc(mul(q,labels[l]),16));
  if(!off.length||!R.length)continue;
  const inputs=[f(H[0],i),...sites.slice(3).map(v=>labels.map((_,l)=>f(v,l)).reduce(mul,[1n]))];
  full.push({anchor:[i,j,k],certificate:certify(inputs,mul(off,R))});
 }
 return {normalized_label_assignments:branches,algebraic_observers:full};
}

function hexagon() {
 const q=P([1,0,3]),vx=P([1,0,-3]),vy=P([0,2]),zero=[],S=sc(q,12);
 const W=[[2,0],[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]];
 const H=W.map(([a,b])=>[sc(q,a),sc(q,b)]),B=W.map(([a,b])=>[sub(sc(vx,a),sc(vy,3*b)),add(sc(vy,a),sc(vx,b))]),sites=[...H,...B];
 const labels=[q,sc(q,3),sc(q,4),...B.map(v=>sub(sc(q,2),v[0]))];
 const full=[];let branches=0;
 for(let i=0;i<9;i++) for(let j=0;j<9;j++)for(let k=0;k<9;k++){
  ++branches;const X=sc(sub(labels[j],labels[i]),3),Y=sub(add(sc(labels[i],3),labels[j]),sc(labels[k],4)),R=add(sq(X),sc(sq(Y),3)),off=sub(R,sq(S));
  const f=(v,l)=>sub(sub(add(R,sq(S)),sc(add(mul(X,v[0]),sc(mul(Y,v[1]),3)),12)),sc(mul(q,labels[l]),144));
  if(!off.length||!R.length)continue;
  const inputs=[f(H[0],i),...sites.filter((_,j)=>![0,1,3].includes(j)).map(v=>labels.map((_,l)=>f(v,l)).reduce(mul,[1n]))];
  full.push({anchor:[i,j,k],certificate:certify(inputs,mul(off,R))});
 }
 return {normalized_label_assignments:branches,algebraic_observers:full};
}

export function emit(hex) {
 const obj=hex?hexagon():square(),L=hex?9:6,rows=new Map(obj.algebraic_observers.map(r=>[r.anchor.join(),r.certificate]));
 const pp=a=>"["+a.join(",")+"]";
 const str=c=>c?"some ⟨"+[c.n,c.den,pp(c.q),"["+c.comb.map(pp).join(",")+"]"].join(",")+"⟩":"none";
 const tag=hex?"Hexagon":"Square",sources=new Map();
 for(let i=0;i<L;i++){
   const group=tag+"Observer"+i;
   const list=Array.from({length:L*L},(_,n)=>str(rows.get([i,Math.floor(n/L),n%L].join())));
   sources.set(group,`module
prelude
public import PolygonObserverSchema
public section
namespace Erdos132.PolygonObserverIdentity.${group}

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def witnesses : Array (Option Certificate) := #[${list.join(",\n")}]
def row (j k : Fin ${L}) := witnesses[j.val*${L}+k.val]!
theorem all_valid : ∀j k : Fin ${L}, let pair:=problem ${hex} ${i} j.val k.val
    checked pair.1 pair.2 (row j k)=true := by decide +kernel
end Erdos132.PolygonObserverIdentity.${group}
#print axioms Erdos132.PolygonObserverIdentity.${group}.all_valid
`);
 }
 return {sources,signed:obj.algebraic_observers.length,individual_cases:obj.normalized_label_assignments};
}
if(typeof process!=="undefined"&&process.argv[1]?.endsWith("emit_observer_identities.mjs")){
 const fs=await import("node:fs"),path=await import("node:path"),crypto=await import("node:crypto");
 const out=process.argv[2];fs.mkdirSync(out,{recursive:true});const rows=[];
 for(const hex of [false,true]){const held=emit(hex);for(const [name,source] of held.sources){
   fs.writeFileSync(path.join(out,name+".lean"),source);rows.push({name,sha256:crypto.createHash("sha256").update(source).digest("hex")});
 }}
 fs.writeFileSync(path.join(out,"generated.json"),JSON.stringify(rows,null,2)+"\n");
}
