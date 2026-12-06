import fs from "node:fs";
const files=[
  "odd-terminal-above-24-549-633.jsonl",
  "odd-terminal-above-24-659-729.jsonl",
  "odd-terminal-above-24-733-823.jsonl",
  "odd-terminal-above-24-833-867.jsonl",
  "odd-terminal-above-24-871-973.jsonl",
  "odd-terminal-above-24-981-993.jsonl",
  "projective-compact-343-529-challenge.jsonl",
  "projective-compact-531-1021-challenge-a.jsonl",
  "projective-compact-531-1021-challenge-b.jsonl",
  "signed-sphere-polynomials-2-1024.csv",
  "terminal-bulk-203-337-challenge.jsonl",
  "terminal-bulk-3-199.jsonl"
];
const audit=function(read,files){const H=read(files.find(p=>p.endsWith(".csv"))).trim().split("\n").slice(1).map(z=>z.split(",").map(Number));const R=new Map(files.filter(p=>p.endsWith(".jsonl")).flatMap(p=>read(p).trim().split("\n").map(z=>JSON.parse(z))).map(r=>[r.n,r]));function hall(r,select,all){const N=new Map,m=t=>(t%r.n+r.n)%r.n,add=z=>{const s=z.map(m).join();if(!N.has(s))N.set(s,N.size);return N.get(s)},rows=r.matrices.filter(select).map(([a,b,c,d])=>{const Z=[add([a,b,c,d])];for(const s of [-1,1]){Z.push(add([a,b+s*a,c,d+s*c]),add([a+s*c,b+s*d,c,d]));if(all)Z.push(add([-s*c,-s*d,s*a,s*b]),add([s*b,-s*a,s*d,-s*c]))}return [...new Set(Z)]}),mate=new Int32Array(N.size).fill(-1);function aug(i,seen){for(const y of rows[i>>1])if(!seen[y]){seen[y]=1;if(mate[y]===-1||aug(mate[y],seen)){mate[y]=i;return true}}return false}let fail=0;for(let i=0;i<2*rows.length;i++)if(!aug(i,new Uint8Array(N.size)))fail++;return fail}const rows=[];for(const h of H){const n=h[0],f=h.at(-1);if(n%2===0||f<=24)continue;const r=R.get(n);if(!r||r.D!==h.length-2||r.terminal!==f||r.matrices.length!==f||new Set(r.matrices.map(a=>a.join())).size!==f)throw Error("wrong endpoints "+n);const G=new Map;for(const [a,b,c,d]of r.matrices){if((a*d-b*c-1)%n!==0)throw Error("determinant");if(!a||!b||!c||!d)continue;if(!G.has(c))G.set(c,new Map);const g=G.get(c);for(const [u,v]of[[a,n+d],[n+d,a]]){if(!g.has(u))g.set(u,[]);g.get(u).push(v)}}let trees=0;for(const gs of G.values()){const seen=new Set;for(const v of gs.keys()){if(seen.has(v))continue;const Q=[v];seen.add(v);let deg=0;for(let i=0;i<Q.length;i++){const A=gs.get(Q[i]);deg+=A.length;for(const z of A)if(!seen.has(z)){seen.add(z);Q.push(z)}}if(deg!==2*(Q.length-1))throw Error("genuine nontree "+n);trees++}}if(hall(r,([a,b,c,d])=>!(c===0&&(a===1&&d===1||a===n-1&&d===n-1)),false)||hall(r,()=>true,true))throw Error("failed physical doubling "+n);rows.push({n,terminal:f,four_nonzero_trees:trees})}return{source_levels:R.size,hard_odd_levels:rows.length,terminal_points:rows.reduce((a,r)=>a+r.terminal,0),four_nonzero_trees:rows.reduce((a,r)=>a+r.four_nonzero_trees,0),rows}};
const report=audit(p=>fs.readFileSync(new URL("../enumeration/"+p,import.meta.url),"utf8"),files);
const pinned=JSON.parse(fs.readFileSync(new URL("all-hard-odd-terminal-results.json",import.meta.url),"utf8"));
if(JSON.stringify(report)!==JSON.stringify(pinned))throw Error("audit output mismatch");
console.log(JSON.stringify(report));
