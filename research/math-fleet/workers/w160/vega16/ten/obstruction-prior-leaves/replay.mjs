import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";

function checkLeaf(points,policies,edges){
 const D=15360, bound=D*D/25;
 const M=Array.from({length:10},()=>Array(10).fill(0n));let total=0n;
 if(!Array.isArray(policies)||policies.length===0)throw Error("empty policies");
 for(let [w,codes]of policies){const z=BigInt(w);if(z<=0n||codes.length!==10)throw Error("policy");total+=z;
 const H=points.map((p,i)=>{let s=codes[i];if(!Number.isSafeInteger(s)||s<0||s>=10240)throw Error("code");
 const m=s%1024,pivot=Math.floor(s/1024);if((m>>pivot)&1)throw Error("pivot saturated");
 const h=p.map((x,i)=>((m>>i)&1)?x:0);h[pivot]=D/2-h.reduce((x,y)=>x+y,0);
 if(h.some((x,j)=>!Number.isSafeInteger(x)||x<0||x>p[j])||h.reduce((x,y)=>x+y,0)!==D/2)throw Error("infeasible half");return h;});
 const N=H.map(h=>{const v=Array(10).fill(0);for(const [u,w] of edges){v[u]+=h[w];v[w]+=h[u];}return v;});
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)M[i][j]+=z*BigInt(N[i].reduce((s,v,k)=>s+v*H[j][k],0));
 }
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)if(M[i][j]>total*BigInt(bound))throw Error("weighted cross cost");
 return 55;
}

function probeWitness(n,record,trees,poly,tri,F,A,checkLeaf){
 const root=tri.simplices[n],visits=[];const point=Array.from({length:10},(_,j)=>record.weights.reduce((s,w,i)=>s+BigInt(w)*BigInt(poly.vertices[root[i]][j]),0n));
 const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);const edges=poly.graphs.find(z=>z.key===poly.target).edges;
 const dot=(a,b)=>a.reduce((s,x,k)=>s+BigInt(x)*BigInt(b[k]),0n);
 for(let u=0;u<A.length;u++){const d=record.roots[u],t=trees[d];if(!t)continue;const vertices=tri.simplices[d].map(i=>poly.vertices[i]);
 const x=A[u].map(j=>point[j]);const den=F[d].map((f,j)=>dot(f,vertices[j]));const L=den.reduce((a,b)=>a*b/gcd(a,b),1n);let coeff=F[d].map((f,k)=>dot(f,x)*L/den[k]);if(coeff.some(a=>a<0n))throw Error("not in claimed donor");
 for(let j=0;j<10;j++)if(coeff.reduce((s,t,i)=>s+t*BigInt(vertices[i][j]),0n)!==x[j]*L)throw Error("barycentric reconstruction");
 function go(tree,vs,bs,path){if(tree?.policies){checkLeaf(vs,tree.policies,edges);visits.push([d,u,path,tree.policies.length]);return;}if(!tree?.children)return;const [i,j]=tree.edge;
 let mid=vs[i].map((a,k)=>(a+vs[j][k])/2);if(mid.some(x=>!Number.isSafeInteger(x)))throw Error("unrepresentable midpoint");
 if(bs[i]>=bs[j]){const a=vs.slice(),b=bs.slice();a[j]=mid;b[i]-=b[j];b[j]*=2n;go(tree.children[0],a,b,path+"0");}
 if(bs[j]>=bs[i]){const a=vs.slice(),b=bs.slice();a[i]=mid;b[j]-=b[i];b[i]*=2n;go(tree.children[1],a,b,path+"1");}}
 go(t,vertices.map(v=>v.map(x=>x*256)),coeff,"");}
 return visits;}

const here=path.dirname(fileURLToPath(import.meta.url)),ten=path.resolve(here,"..");
const bind=JSON.parse(fs.readFileSync(path.join(here,"bindings.json")));
const data={};
for(const [name,p] of Object.entries(bind.inputs)){
 const b=fs.readFileSync(path.join(ten,name));
 if(b.length!==p.bytes || createHash("sha256").update(b).digest("hex")!==p.sha256 || createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")!==p.git_blob)throw Error("source mismatch "+name);
 let raw=b.toString("utf8");if(name.startsWith("hosted-regions/"))raw=raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3');
 data[name]=JSON.parse(raw);
}
const trees=Object.assign({},...Object.entries(data).filter(([k])=>k.startsWith("hosted-regions/")).map(([k,v])=>v));
const poly=data["polytope.json"],tri=data["triangulation.json"],F=data["simplex-facet-forms.json"],A=data["symmetry-cover.json"].automorphisms;
const graph=poly.graphs.find(g=>g.key===poly.target),edge=new Set(graph.edges.map(([i,j])=>[i,j].sort().join(",")));
for(const g of A){if(new Set(g).size!==10||g.some((v,i)=>g[v]!==i)||!graph.edges.every(([i,j])=>edge.has([g[i],g[j]].sort().join(","))))throw Error("graph symmetry");}
const result={};for(const [i,record] of Object.entries(data["symmetry-947/certificate.json"].witnesses))result[i]=probeWitness(Number(i),record,trees,poly,tri,F,A,checkLeaf);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(fs.readFileSync(path.join(here,"matches.json")))))throw Error("prior witness evidence differs");
console.log(JSON.stringify({witnesses:Object.keys(result).length,already_in_a_verified_leaf:Object.values(result).filter(x=>x.length).length,without_a_match:Object.keys(result).filter(k=>!result[k].length).map(Number),visits:Object.values(result).flat().length}));
