"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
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
  if(!lines.at(-1)?.startsWith("return "))throw Error("No returned original "+name);return Function("M","d",name==="force3"?"r":"b",lines.join("\n"));
 }
 return {force3:program("force3"),force15:program("force15")};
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
function rawGreenClosure(source,roots){
 const M=(1n<<218n)-1n,fs=leafArithmetic(source),ds=Array.from({length:108},(_,i)=>BigInt(i+1));let steps=0;
 function clean(r,b){for(let k=0;k<218;k++){if(r&b)break;let B=b,R=r;for(let i=0;i<108;i++)B|=fs.force3(M,ds[i],r);B&=M;for(let i=0;i<15;i++)R|=fs.force15(M,ds[i],B);R&=M;steps++;if(R===r&&B===b)break;r=R;b=B;}return[r,b];}
 return{clean,calls:()=>steps};
}
function recheckDirectWrittenCase(baseline,direct,caseIndex,part,mod){
 const core=rawGreenClosure(baseline),selector=makeGreenPackedSelector(),seq=/private theorem (segment(\d+)_(\d+)) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\s*\(chunk (\d+) (0x[0-9a-f]+|[0-9]+)\)/g;
 const section=direct.slice(direct.indexOf("namespace P"+caseIndex+"\n"),direct.indexOf("end P"+caseIndex+"\n"));if(!section)throw Error("Empty candidate case");
 const paths=new Map([...section.matchAll(/lemma (s\d+_\d+) : C \((0x[0-9a-f]+),(0x[0-9a-f]+)\) :=\s*ck (\d+) "([A-Za-z0-9+/]+)"/g)].map(m=>[m[1],m]));const orig=[...baseline.matchAll(seq)];if(paths.size!==orig.length)throw Error("Rows");let roots=0,sites=0,leaves=0,hash=2166136261;const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";for(let j=part;j<orig.length;j+=mod){
 const m=orig[j],match=paths.get("s"+m[2]+"_"+m[3]);if(!match||match[2]!==m[4]||match[3]!==m[5])throw Error("State");roots++;
 const events=[];let t=BigInt(m[7]);function oldOuter(n){if(!n)throw Error("Original fuel");if(t&1n){events.push(Number((t>>1n)&255n));t>>=9n;oldOuter(n-1);oldOuter(n-1);return;}let h=Number(t>>4n&31n)+1,w=Number(t>>9n&2047n);t>>=20n;let s=t&((1n<<BigInt(w))-1n);t>>=BigInt(w);function oldNode(z){if(!z){events.push(255);return;}if(s&1n){events.push(Number((s>>1n)&255n));s>>=9n;oldNode(z-1);oldNode(z-1);}else{s>>=1n;events.push(255);}}oldNode(h);if(s)throw Error("original residual");}oldOuter(+m[6]);if(t)throw Error("Original trailer");
 let code=0n,e=0;for(const c of match[5])code=(code<<6n)+BigInt(alphabet.indexOf(c));function visit(k,r,b){if(!k)throw Error("Direct fuel");const branch=Boolean(code&1n);code>>=1n;if(!branch){if(events[e++]!==255)throw Error("Scalar leaf mismatch");leaves++;return;}
 const [R,B]=core.clean(r,b),p=selector.pick(R,B);if(p!==events[e++])throw Error("Candidate computes a different split "+caseIndex+"/"+m[1]+"/"+e+" "+p+" vs "+events[e-1]);sites++;hash=Math.imul(hash^p,16777619)>>>0;const bit=1n<<BigInt(p);visit(k-1,r|bit,b);visit(k-1,r,b|bit);}visit(+match[4],BigInt(m[4]),BigInt(m[5]));if(e!==events.length||code)throw Error("Direct trailer");}
 return{caseIndex,part,mod,roots,sites,leaves,literal_original_steps:core.calls(),site_digest_fnv32:hash};
}
const root=process.argv[2];if(!root)throw Error("Pass the math-work worker directory");
const p=JSON.parse(fs.readFileSync(path.join(__dirname,"source.json"),"utf8"));
function bound(base,row){const data=fs.readFileSync(path.join(base,row.path));if(crypto.createHash("sha256").update(data).digest("hex")!==row.sha256)throw Error("Changed "+row.path);return data.toString("utf8");}
const direct=bound(__dirname,{path:p.upstream_file,sha256:p.source.sha256}),parts=Number(process.argv[3]||12),sub=process.argv[4];if(!Number.isSafeInteger(parts)||parts<1)throw Error("Bad split count");const sources=p.original_case_inputs.map(x=>bound(root,x));let done=0,leaves=0,nodes=0,steps=0;
for(let part=0;part<parts;part++){if(sub!==undefined&&part!==Number(sub))continue;for(let i=0;i<4;i++){const r=recheckDirectWrittenCase(sources[i],direct,i+1,part,parts);console.log(JSON.stringify(r));done+=r.roots;nodes+=r.sites;leaves+=r.leaves;steps+=r.literal_original_steps;}}
if(sub===undefined&&(done!==p.packets||leaves!==p.leaves||nodes!==p.expected_branch_sites))throw Error("Incomplete whole proof traversal");console.log(JSON.stringify({roots:done,sites:nodes,scalar_terminals:leaves,original_propagation_steps:steps}));
