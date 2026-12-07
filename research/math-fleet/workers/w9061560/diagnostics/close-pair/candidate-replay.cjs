"use strict";
const fs=require("node:fs"), crypto=require("node:crypto"), path=require("node:path");
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function leafArithmetic(source){
 function program(name){
  const anchor="def "+name+" ",begin=source.indexOf(anchor);if(begin<0)throw Error("Definition not found "+name);
  let statements=[],cur="";for(const l of source.slice(begin).split("\n").slice(1)){if(!/^  /.test(l))break;if(/^  \S/.test(l)){if(cur)statements.push(cur);cur=l.trim();}else cur+=" "+l.trim();}if(cur)statements.push(cur);
  let vars=["M","d","b","r","u"],lines=[];
  function expr(s){const tok=s.match(/[()]|[A-Za-z_.][A-Za-z_0-9.]*|\d+|\*/g);let i=0;
   function one(){const q=tok[i++];if(q==="("){const v=one();if(tok[i++]!==")")throw Error("Unbalanced original term: "+s);return v;}
    if(q==="Nat.lor"||q==="Nat.land")return "("+one()+(q==="Nat.lor"?"|":"&")+one()+")";
    if(q==="shR1"||q==="shL1"){const m=one(),n=one(),x=one();return "(("+x+(q==="shR1"?">>":"<<")+n+")&"+m+")";}
    if(/^\d+$/.test(q))return q+"n";if(vars.includes(q))return q;throw Error("Unsupported source "+q);}
   let v=one();if(tok[i]==="*"){i++;v="("+v+"*"+one()+")";}if(i!==tok.length)throw Error("Unparsed original: "+s);return v;
  }
  for(const s of statements){let v=/^let (\w+) := (.*)$/.exec(s);if(v){const e=expr(v[2]);vars.push(v[1]);lines.push("const "+v[1]+" = "+e+";");}else lines.push("return "+expr(s)+";");}
  if(!lines.at(-1)?.startsWith("return "))throw Error("No returned original "+name);return Function("M","d",name==="force3"?"r":"b","u",lines.join("\n"));
 }
 return {force3:program("force3"),force15:program("force15"),two15At:program("two15At")};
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
function makeSparseBlue(){
 const max=218,M=(1n<<218n)-1n,bit=Array.from({length:436},(_,i)=>1n<<BigInt(i));const revDot=Array.from({length:max},(_,i)=>bit[217-i]),evMid=Array.from({length:max},(_,i)=>bit[i>>1]),dilDot=Array.from({length:max},(_,i)=>bit[2*i]),off=Array.from({length:max},(_,i)=>BigInt(2*i-217));
 function forced(r,b,stats,changedRed){let rev=0n,ev=0n,od=0n,dil=0n;const ids=[];let m=r;while(m){const nx=m&(m-1n),i=(m^nx).toString(2).length-1;m=nx;ids.push(i);rev|=revDot[i];dil|=dilDot[i];if(i&1)od|=evMid[i];else ev|=evMid[i];}
 for(const x of ids){if(changedRed!==undefined&&!(changedRed&bit[x]))continue;const shift=off[x],L=shift<0?rev>>(-shift):rev<<shift,R=dil>>BigInt(x),md=(x&1)?od<<BigInt((x+1)>>1):ev<<BigInt(x>>1);b|=(L|R|md)&~bit[x];}return b&M;}
 return {forced};}
function parseWindows(source){
 const start=source.indexOf("private def nearWindows : List NearWindow := [");
 const stop=source.indexOf("\n\nprivate def canForceRed",start);
 if(start<0||stop<0)throw Error("Missing original interval geometry");
 const rows=[...source.slice(start,stop).matchAll(/\((\d+), (0x[0-9a-f]+), (\d+), (0x[0-9a-f]+)\)/g)].map(m=>[Number(m[1]),BigInt(m[2]),BigInt(m[3]),BigInt(m[4])]);
 const field=((1n<<(4n*218n))-1n)/15n;
 if(rows.length!==15)throw Error("Need the fifteen actual directions");
 for(const [j,G,S,V]of rows){const d=BigInt(j+1),h=4n*d;
  if(S!==14n*h||G!==((1n<<(15n*h))-1n)/((1n<<h)-1n)||V!==(field&((1n<<(4n*(218n-14n*d)))-1n)))throw Error("Unbound original window");
 }
 if(!rows.every((r,i)=>r[0]===i))throw Error("Noncanonical original direction order");
 const stages=[128,64,32,16,8,4,2,1].map(k=>{const v=BigInt(k);return[3n*v,((1n<<v)-1n)*(((1n<<1024n)-1n)/((1n<<(4n*v))-1n))]});
 const spread=x=>{for(const [h,m]of stages)x=(x|(x<<h))&m;return x};
 return function filtered(R,B,M,fs,stats,check) {
  const orig=R;let saved=0;const r4=spread(R),b4=spread(B);
  for(const [i,G,S,V]of rows){
   if(R&B)break;
   const red=(r4*G)>>S,blue=(b4*G)>>S,blocked=red|(red>>1n)|(red>>2n)|(red>>3n);
   const starts=V&(blue>>1n)&(blue>>2n)&(blue>>3n);
   if((starts^(starts&blocked))!==0n){R|=fs.force15(M,BigInt(i+1),B);saved++;}
  }
  stats.real_red_calls=(stats.real_red_calls||0)+saved;
  if(check){let full=orig;for(let d=1n;d<=15n;d++)full|=fs.force15(M,d,B);full&=M;
   if((R&B)?!(full&B):(R&M)!==full)throw Error("Gated red closure disagrees with full original propagation");
   stats.red_comparisons=(stats.red_comparisons||0)+1;
  }
  return R;
 }
}
function makeClosePairPicker(source) {
 const rows=[...source.substring(source.indexOf("private def nearWindows"),source.indexOf("private def canForceRed")).matchAll(/\((\d+), (0x[0-9a-f]+), (\d+), (0x[0-9a-f]+)\)/g)].map(m=>[Number(m[1]),BigInt(m[2]),BigInt(m[3]),BigInt(m[4])]);
 const marks=(1n<<218n)-1n, field=((1n<<872n)-1n)/15n;
 if(rows.length!==15||rows.some(([i,G,S,V],n)=>i!==n||S!==56n*BigInt(i+1)||G!==((1n<<(60n*BigInt(i+1)))-1n)/((1n<<(4n*BigInt(i+1)))-1n)||V!==(field&((1n<<BigInt(4*(218-14*(i+1))))-1n))))throw Error("Wrong original direction geometry");
 const layers=[128,64,32,16,8,4,2,1].map(k=>{const v=BigInt(k);return[3n*v,((1n<<v)-1n)*(((1n<<1024n)-1n)/((1n<<(4n*v))-1n))]});
 const spread=x=>{for(const [shift,mask] of layers)x=(x|(x<<shift))&mask;return x};
 return function pickDot(R,B,M,fs,stats,check) {
  if((R&B)!==0n || ((R|B)&~marks)!==0n)throw Error("Split on an unclipped or clashing state");
  const u=M^(R|B),udot=u&(-u),r4=spread(R),b4=spread(B),u4=field^(r4|b4);
  const low4=u4&(-u4);let best=0n;
  for(const [i,G,S,V] of rows){
   if(best===low4)break;
   stats.pair_directions=(stats.pair_directions||0)+1;
   const blue=(b4*G)>>S;
   const possible=V&blue&(blue>>2n)&(blue>>3n),start=possible^(possible&(blue>>1n));
   if(!start)continue;
   const red=(r4*G)>>S,blocked=red|(red>>1n)|(red>>2n)|(red>>3n),good=start^(start&blocked);
   if(!good)continue;
   const cover=good*G,mark=u4&(cover|(cover>>1n)|(cover>>2n)|(cover>>3n));
   best|=mark;best&=-best;
   stats.pair_nonempty=(stats.pair_nonempty||0)+1;
  }
  const dot=best?1n<<BigInt((best.toString(2).length-1)/4):udot||1n;
  if(check){let pool=0n;for(let d=1n;d<=15n;d++)pool|=fs.two15At(M,d,B,u);
   const v=pool||u,ref=v?(v&-v):1n;
   if(ref!==dot)throw Error("Different internal split on R="+R.toString(16)+", B="+B.toString(16));
   stats.pair_compared=(stats.pair_compared||0)+1;
  }
  return dot;
 }
}
function makeSparseRunner(direct, compiler, scoring, sparseFactory){
 const M=(1n<<218n)-1n,ds=Array.from({length:108},(_,i)=>BigInt(i+1)),fs=compiler(direct),sparse=sparseFactory(),point=scoring().pick;
 const filtered=parseWindows(direct), splitDot=makeClosePairPicker(direct);
 const roots=[...direct.matchAll(/lemma (s\d+_\d+) : C \((0x[\da-f]+),(0x[\da-f]+)\) :=\s*ck (\d+) "([A-Za-z0-9+/]+)"/g)];
 if(roots.length!==1110)throw Error("Lost concrete root");
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function run(index, verifyEachStep=false, original=false){
  const m=roots[index];let tape=0n;for(const ch of m[5])tape=tape*64n+BigInt(A.indexOf(ch));
  const stats={root:index,outer:0,leaves:0,inner:0,closed:0,force:0,fixed:0,blue_comparisons:0,ms:0};const started=Date.now();
  function clean(limit,r,b){r&=M;b&=M;for(let n=0;n<limit;n++){if(r&b)break;let B=b,R=r;if(original||verifyEachStep){for(const d of ds)B|=fs.force3(M,d,r);B&=M;}if(!original){const f=sparse.forced(r,b);if(verifyEachStep){if(f!==B)throw Error("blue propagation differs");stats.blue_comparisons++;}B=f;}R=filtered(R,B,M,fs,stats,verifyEachStep);R&=M;stats.force++;
   if(R===r&&(original?B===b:true)){stats.fixed++;return[R,B];}r=R;b=B;
  }return[r,b]}
  function scalar(k,r,b){const [R,B]=clean(k===0?7:k===6?4:2,r,b);if(R&B){stats.closed++;return true;}if(!k)return false;
   const dot=splitDot(R,B,M,fs,stats,verifyEachStep);stats.inner++;return scalar(k-1,R|dot,B)&&scalar(k-1,R,B|dot);
  }
  function tree(k,r,b){if(!k)throw Error("Fuel");const branch=Boolean(tape&1n);tape>>=1n;if(!branch){stats.leaves++;return scalar(6,r,b);}
   stats.outer++;const [R,B]=clean(218,r,b),bit=1n<<BigInt(point(R,B));return tree(k-1,r|bit,b)&&tree(k-1,r,b|bit);
  }
  const success=tree(Number(m[4]),BigInt(m[2]),BigInt(m[3]));if(!success||tape)throw Error("Open or unused data at root "+index);stats.ms=Date.now()-started;return stats;
 }
 return {run,roots:roots.length};
}
const lean=fs.readFileSync(process.argv[3]), concrete=lean.toString("utf8");
if(sha(lean)!=="569a7be91df31219ceb80298c724b5baf61e52842d950cbbe68d720cf02230ca"||concrete.split("let p := pairPoint t").length!==3)throw Error("Wrong split source");
const data=fs.readFileSync(process.argv[2]);
if(sha(data)!=="41ee7a142c893d4a9f9e2a466b0e2173178460520b6624014873070f11547c51")throw Error("Wrong exact gated proof");
const runner=makeSparseRunner(data.toString("utf8"),leafArithmetic,makeGreenPackedSelector,makeSparseBlue);
const count=Number(process.argv[4]||1), part=Number(process.argv[5]||0);
if(!Number.isSafeInteger(count)||count<1||!Number.isSafeInteger(part)||part<0||part>=count)throw Error("Bad partition");
let totals={}, verified=0;
for(let i=part;i<runner.roots;i+=count){const r=runner.run(i,i%13===0);verified++;for(const [k,v]of Object.entries(r))if(!["root","ms"].includes(k))totals[k]=(totals[k]||0)+v;}
if(count===1&&(verified!==1110||totals.outer!==631121||totals.leaves!==632231||totals.inner!==5333513||totals.closed!==5965744))throw Error("Changed original proof coverage");
console.log(JSON.stringify({status:"ARITHMETIC_REPLAY_PASSED",source_sha256:sha(data),residue:part,modulus:count,packets:verified,...totals}));
