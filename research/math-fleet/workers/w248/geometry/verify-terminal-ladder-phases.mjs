import fs from "node:fs";
const inputs=[
  "odd-terminal-above-24-549-633.jsonl",
  "odd-terminal-above-24-659-729.jsonl",
  "odd-terminal-above-24-733-823.jsonl",
  "odd-terminal-above-24-833-867.jsonl",
  "odd-terminal-above-24-871-973.jsonl",
  "odd-terminal-above-24-981-993.jsonl",
  "projective-compact-343-529-challenge.jsonl",
  "projective-compact-531-1021-challenge-a.jsonl",
  "projective-compact-531-1021-challenge-b.jsonl",
  "terminal-bulk-203-337-challenge.jsonl",
  "terminal-bulk-3-199.jsonl"
];
const read=name=>fs.readFileSync(new URL(name,import.meta.url),"utf8");
const ladder=function(r){const n=r.n,mod=x=>(x%n+n)%n,J=([a,b,c,d])=>[mod(-c),mod(-d),a,b],F=new Map;for(const M of r.matrices){const P=[M,J(M),J(J(M)),J(J(J(M)))];const k=P.map(v=>[v[0],v[2]].join()).sort()[0];if(!F.has(k))F.set(k,[]);F.get(k).push(M)}const T=[];for(const [key,pts]of F){const root=pts[0],P=[root,J(root),J(J(root)),J(J(J(root)))],ax=P.some(([a,b,c,d])=>a===1&&c===0);if(ax)continue;const rows=[new Set,new Set,new Set,new Set];for(const[a,b,c,d] of pts){const i=P.findIndex(g=>g[0]===a&&g[2]===c),g=P[i];rows[i].add(mod(g[3]*b-g[1]*d))}if([...rows[0]].some(t=>!rows[2].has(t))||[...rows[1]].some(t=>!rows[3].has(t))||rows[0].size!==rows[2].size||rows[1].size!==rows[3].size)throw Error("pair");const U=new Set([...rows[0],...rows[1]]),D=new Set([...rows[0]].filter(t=>rows[1].has(t))),seen=new Set,comp=[];for(const i of U){if(seen.has(i))continue;const Q=[i];seen.add(i);for(let j=0;j<Q.length;j++)for(const h of [-2,-1,1,2]){const u=mod(Q[j]+h);if(U.has(u)&&!seen.has(u)){Q.push(u);seen.add(u)}}comp.push(Q.filter(t=>D.has(t)).length)}T.push({n,key,pts:pts.length,C:U.size,D:D.size,components:comp,large:comp.some(z=>z>=2)})}return T};
const matchingDeficit=function audit(r,mode){const {n,matrices:A}=r,m=x=>(x%n+n)%n,V=new Map;function add(z){const k=z.map(m).join();if(!V.has(k))V.set(k,V.size);return V.get(k)}const E=A.map(([a,b,c,d])=>[add([a,b,c,d]),add([a,a+b,c,c+d]),...(mode&1?[add([a,b-a,c,d-c])]:[]),add([-c,-d,a,b]),...(mode&2?[add([c,d,-a,-b])]:[])]),mate=new Int32Array(V.size).fill(-1);function aug(i,ss){for(const z of E[i>>1])if(!ss[z]){ss[z]=1;if(mate[z]===-1||aug(mate[z],ss)){mate[z]=i;return true}}return false}let fail=0;for(let i=0;i<2*A.length;i++)if(!aug(i,new Uint8Array(V.size)))fail++;return fail};
const source=new Map(inputs.flatMap(p=>read("../enumeration/"+p).trim().split("\n").map(s=>JSON.parse(s))).map(r=>[r.n,r]));
const result=JSON.parse(read("terminal-ladder-phases.json"));
for(const r of result.rows){const F=source.get(r.n),z=ladder(F);if(z.some(v=>2*v.C>=r.n)||z.length!==r.nonaxial||z.filter(v=>v.D).length!==r.horizontal_tori||z.reduce((s,v)=>s+v.D,0)!==r.horizontal_columns||JSON.stringify(z.filter(v=>v.large).map(v=>({key:v.key,cluster_double_counts:v.components})))!==JSON.stringify(r.multiple)||matchingDeficit(F,1)!==0||matchingDeficit(F,0)!==r.one_rotation_and_one_translation_deficit)throw Error("ladder verification at "+r.n);}
console.log("Passed all 285 original terminal phase and one-sided-rotation Hall replays.");
