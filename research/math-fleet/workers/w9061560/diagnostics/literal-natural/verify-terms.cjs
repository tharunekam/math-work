"use strict";
const fs=require("node:fs"), crypto=require("node:crypto");
function auditCompactBoardTerms(original,generated){
 const check=(b,m)=>{if(!b)throw Error(m)},opts="set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n",matches=(r,s)=>[...s.matchAll(r)],roles=[];
 const readCode=text=>{let n=0n,t=1n;for(let i=text.length-1;i>=0;i--){const c=text.charCodeAt(i),q=c>=97&&c<=122?c-71:c>=65&&c<=90?c-65:c>=48&&c<=57?c+4:c===43?62:c===47?63:-1;check(q>=0,"Invalid original tape byte");n+=BigInt(q)*t;t*=64n;}return n;};
 check(!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(generated)&&!/^set_option (?:maxHeartbeats|maxRecDepth) \d+$/m.test(generated),"Forbidden proof construct or global options");
 const NS=(s,c)=>{const a=s.indexOf("namespace P"+c+"\n"),b=s.indexOf("\nend P"+c,a);check(a>=0&&b>a,"Missing actual case namespace");return s.slice(a,b);};
 for(const c of [1,2,3,4]){const s=NS(original,c),t=NS(generated,c);
  const old=matches(/^lemma (s(\d+)_(\d+)) : C \((0x[\da-f]+),(0x[\da-f]+)\) :=\s*ck (\d+) "([A-Za-z0-9+/]+)"/gm,s);
  const fresh=new Map(),actualName=new Map(),pairRegex=new RegExp(opts+"private theorem (q(\\d+)_(\\d+)) : T\\2 (0x[0-9a-f]+) ∧ T\\2 (0x[0-9a-f]+) :=\\n  ⟨ck (\\d+) (0x[0-9a-f]+), ck (\\d+) (0x[0-9a-f]+)⟩","g");
  for(const [,name,p,i,z1,z2,k1,t1,k2,t2]of matches(pairRegex,t)){for(const [off,z,k,code]of [[0,z1,k1,t1],[1,z2,k2,t2]]){const key="s"+p+"_"+(Number(i)*2+off);check(!fresh.has(key),"Duplicate generated pair");fresh.set(key,[z,k,code]);actualName.set(key,name+"."+(1+off));}}
  const single=new RegExp(opts+"lemma (s(\\d+)_(\\d+)) : T\\2 (0x[0-9a-f]+) :=\\n  ck (\\d+) (0x[0-9a-f]+)","g");
  for(const [,name,,,z,k,code]of matches(single,t)){check(!fresh.has(name),"Duplicate generated singleton");fresh.set(name,[z,k,code]);actualName.set(name,name);}
  check(fresh.size===old.length&&new Set(old.map(r=>r[1])).size===old.length,"Incomplete guard list");
  let checked=0,depth=0;
  for(const [,name,p,,red,blue,k,code]of old){const row=fresh.get(name);check(!!row&&k===row[1]&&readCode(code)===BigInt(row[2]),"Literal proof tape or fuel differs at "+name);const rg=BigInt(new RegExp("def red"+p+" : Nat := (0x[0-9a-f]+)").exec(t)[1]),bg=BigInt(new RegExp("def blue"+p+" : Nat := (0x[0-9a-f]+)").exec(t)[1]);const f=RegExp("private abbrev T"+p+" \\(z : Nat\\) := C \\(follow (\\d+) \\(red"+p+", blue"+p+"\\) z\\)").exec(t);check(f,"Missing declared root");let R=rg,B=bg,z=BigInt(row[0]),d=0;for(;d<Number(f[1])&&z!==1n;d++,z/=512n){const q=Number(z%512n),pt=q%256;check(pt<218,"Invalid signed split coordinate");if(q>=256)R|=1n<<BigInt(pt);else B|=1n<<BigInt(pt);}
  check(z===1n&&R===BigInt(red)&&B===BigInt(blue),"Decoded constraint pair differs at "+name);checked++;depth+=d;}
  let joins=0;for(const m of matches(/private theorem closed(\d+) : ClosedState 218 \(red\1, blue\1\) :=\n([^\n]+)/g,s)){const [,p,term]=m;const j=new RegExp("private theorem closed"+p+" : ClosedState 218 \\(red"+p+", blue"+p+"\\) :=\\n([^\\n]+)").exec(t);check(j&&j[1]===term.replace(/\bs\d+_\d+\b/g,x=>actualName.get(x)),"Original split tree or pair projection changed");joins++;}
  roles.push({case:c,root_masks:checked,literal_tapes:checked,branch_positions:depth,profile_joins:joins});
 }
 check(roles.reduce((a,b)=>a+b.root_masks,0)===1110&&roles.reduce((a,b)=>a+b.profile_joins,0)===15,"Incomplete P110 certificate");return roles;
}
const read=(p,h)=>{const s=fs.readFileSync(p,"utf8");if(crypto.createHash("sha256").update(s).digest("hex")!==h)throw Error("Input hash mismatch");return s;};
const original=read(process.argv[2],"78cebda6dd7911655f16c08fc82d3e241363ee3e814ca143836596238e0d9c0d"), alternative=read(process.argv[3],"498fbaead43f2ba485e86621de43719364d7c7cb9f30321e028be01bc5ca9df1");
console.log(JSON.stringify(auditCompactBoardTerms(original,alternative)));
