import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";

function independent(root,tree,old,poly,tri){
 if(poly.scale!==60)throw Error("normalization");const edges=poly.graphs.find(x=>x.key===poly.target).edges;
 const scale=15360n,bound=scale*scale/25n,result={root,positive_leaves:0,prior_leaves_revalidated:0,new_leaves:0,new_internal_splits:0,policy_rows:0,weighted_cross_checks:0};
 const points=tri.simplices[root].map(i=>poly.vertices[i].map(x=>256n*BigInt(x)));
 function step(vs,node,prior){if(node.policies){if(prior?.children)throw Error("discarded a prior subdivision");if(prior?.policies){if(JSON.stringify(prior.policies)!==JSON.stringify(node.policies))throw Error("altered historical positive leaf");result.prior_leaves_revalidated++;}else result.new_leaves++;
 if(!Array.isArray(node.policies)||!node.policies.length)throw Error("empty certificate");const totals=Array(55).fill(0n);let sum=0n;
 for(const spec of node.policies){if(!Array.isArray(spec)||spec.length!==2||!(typeof spec[0]==="string"&&/^[1-9][0-9]*$/.test(spec[0])||Number.isSafeInteger(spec[0])&&spec[0]>0))throw Error("integer mass");let m=BigInt(spec[0]);sum+=m;const codes=spec[1];if(codes.length!==10)throw Error("endpoint count");let hs=vs.map((v,i)=>{const code=codes[i],j=code>>>10,mask=code%1024;if(!Number.isSafeInteger(code)||code<0||code>=10240||((mask>>j)&1))throw Error("selector");let h=Array(10).fill(0n);for(let l=0;l<10;l++)if(mask>>l&1)h[l]=v[l];h[j]=scale/2n-h.reduce((a,b)=>a+b,0n);if(h.some((w,k)=>w<0n||w>v[k])||h.reduce((a,b)=>a+b,0n)!==scale/2n)throw Error("infeasible half");return h;});
 for(let i=0,at=0;i<10;i++)for(let j=0;j<=i;j++,at++){
 let ordered=0n;for(const [u,w] of edges)ordered+=hs[i][u]*hs[j][w]+hs[i][w]*hs[j][u];totals[at]+=m*ordered;}
 result.policy_rows++;}
 if(totals.some(x=>x>bound*sum))throw Error("weighted cost");result.positive_leaves++;result.weighted_cross_checks+=55;return;}
 if(!node.children||node.children.length!==2||node.edge.length!==2||!node.edge.every(Number.isSafeInteger))throw Error("unresolved region");
 const [i,j]=node.edge;if(!(0<=i&&i<j&&j<10))throw Error("split indices");if(prior?.children&&JSON.stringify(prior.edge)!==JSON.stringify(node.edge))throw Error("altered prior branch");if(!prior?.children)result.new_internal_splits++;
 const mid=vs[i].map((x,k)=>{const t=x+vs[j][k];if(t%2n)throw Error("rounded midpoint");return t/2n;});const l=vs.slice(),r=vs.slice();l[j]=mid;r[i]=mid;step(l,node.children[0],prior?.children?.[0]);step(r,node.children[1],prior?.children?.[1]);}
 if(points.some(v=>v.some(z=>z<0n)||v.reduce((a,b)=>a+b,0n)!==scale))throw Error("normalization");step(points,tree,old);return result;
}

const here=path.dirname(fileURLToPath(import.meta.url)),ten=path.resolve(here,".."),root=Number(process.argv[2]);
const manifest=JSON.parse(fs.readFileSync(path.join(here,"checked-roots.json")));
if(!Object.hasOwn(manifest.roots,root))throw Error("unrecognized root "+root);
function read(dir,p,pin,historical=false){const b=fs.readFileSync(path.join(dir,p)),s=b.toString("utf8"),h=createHash("sha256").update(b).digest("hex"),g=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");if(b.length!==pin.bytes||h!==pin.sha256||g!==pin.git_blob)throw Error("source mismatch "+p);return JSON.parse(historical?s.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'):s);}
const c=manifest.roots[root],poly=read(ten,"polytope.json",manifest.polytope),tri=read(ten,"triangulation.json",manifest.triangulation),old=read(ten,"hosted-regions/root-"+root+".json",c.historical,true),newTree=read(here,"root-"+root+".json",c.complete);
const result=independent(root,newTree[root],old[root],poly,tri);
if(JSON.stringify(result)!==JSON.stringify(c.result))throw Error("unexpected result");
console.log(JSON.stringify(result));
