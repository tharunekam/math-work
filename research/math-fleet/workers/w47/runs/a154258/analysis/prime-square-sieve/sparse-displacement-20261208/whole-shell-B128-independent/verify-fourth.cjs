"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const dir=path.resolve(process.argv[2]),out=path.resolve(process.argv[3]);
const {parseExact,auditNative}=require(path.join(dir,"replay-native-pari-exact.js"));
const {verifyCurveChain}=require(path.join(dir,"verify-competing-curves.js"));
const {translateAtlas}=require(path.join(dir,"sparse-range-translate-certified-primes.js"));
const root=JSON.parse(fs.readFileSync(path.join(dir,"proth-simultaneous.json"))).find(v=>v.B===128);
const pool=JSON.parse(fs.readFileSync(path.join(dir,"prime-residual-candidates.json"))).roots.find(v=>v.B===128);
const certs=[],hard=new Set(),done=new Set();
for(const name of fs.readdirSync(path.join(dir,"whole-shell-B128-native")).filter(s=>s.startsWith("shell-B128-block-")).sort()){
 const buf=fs.readFileSync(path.join(dir,"whole-shell-B128-native",name)),rows=parseExact(buf.toString());
 for(const row of rows){const idx=Number(row.index),g=pool.groups[idx],audit=auditNative(row.certificate,verifyCurveChain);
 if(audit.root!==g.r||done.has(idx)||BigInt(root.m)**2n-BigInt(g.displacement)!==BigInt(g.r))throw Error("bad prime source");
 done.add(idx);g.rows.forEach(r=>hard.add(r.u));certs.push({idx,D:g.displacement,prime:g.r,path:name,sha256:crypto.createHash("sha256").update(buf).digest("hex"),audit});
 console.log(idx,audit.elliptic_links,audit.affine_additions+audit.affine_doublings);}
}
if(certs.length!==21||hard.size!==37)throw Error("incomplete original target set");
certs.sort((a,b)=>a.idx-b.idx);
const z=translateAtlas(root.m,certs.map(c=>c.D));
if(z.count_all_eligible_offsets!==902023)throw Error("domain mismatch");
Object.assign(z,{certified_primes:certs.length,all_initial_radius128_targets:hard.size,prime_certificates:certs,
  elliptic_links:certs.reduce((n,c)=>n+c.audit.elliptic_links,0),affine_operations:certs.reduce((n,c)=>n+c.audit.affine_doublings+c.audit.affine_additions,0),
  lucas_nodes_with_repetitions:certs.reduce((n,c)=>n+c.audit.lucas_nodes,0),exit:0});
fs.writeFileSync(out,JSON.stringify(z,null,2)+"\n");
console.log(JSON.stringify({closed:z.covered_by_verified_competitors,domain:z.count_all_eligible_offsets,links:z.elliptic_links,operations:z.affine_operations,prime_certificates:certs.length}));
