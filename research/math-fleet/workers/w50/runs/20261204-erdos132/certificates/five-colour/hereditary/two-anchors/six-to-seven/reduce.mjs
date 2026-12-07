import fs from "node:fs";
import {createHash} from "node:crypto";
function collectFrames(models,n,shapes){
 const indices=Array.from({length:n+1},(_,i)=>i); const slot=(i,j)=>j*(j-1)/2+i;
 const eqkey=(a,e)=>a.join(',')+'|'+e.join('');
 function remove(c,i){const ids=c.s.map((_,j)=>j).filter(j=>j!==i),e=[];for(let z=1;z<ids.length;++z)for(let t=0;t<z;++t)e.push(c.e[slot(ids[t],ids[z])]);return eqkey(ids.map(j=>c.s[j]),e);}
 function catalog(m){const bank=Object.fromEntries(shapes.map(t=>[t,new Map()])),hits=Object.fromEntries(shapes.map(t=>[t,0])),repeated=Object.fromEntries(shapes.map(t=>[t,0])),roots=new Map();
 const permBySize=new Map();for(const k of [...new Set(shapes.map(t=>t.length===6?4:t.length===10?5:6))]){let specs=[];function rec(a,mask){if(a.length===k){specs.push([a.slice(),indices.slice(0,m).filter(i=>!(mask&(1<<i)))]);return;}for(let i=0;i<m;i++)if(!(mask&(1<<i))){a.push(i);rec(a,mask|(1<<i));a.pop();}}rec([],0);permBySize.set(k,specs);}
 for(const[id,w]of models[m]){const mat=Array.from({length:m},()=>Array(m).fill(-1));let h=0;for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)mat[a][b]=mat[b][a]=w[h++];
 for(const[k,specs]of permBySize.entries())for(const[A,rest]of specs){let tag='',sz=0;const hmap=[-1,-1,-1,-1,-1];for(let a=0;a<k;a++)for(let b=a+1;b<k;b++){const h=mat[A[a]][A[b]];if(hmap[h]===-1)hmap[h]=sz++;tag+=hmap[h];}
 const destination=bank[tag];if(!destination)continue;hits[tag]++;const completions=[];function fill(raw,map,next){if(raw===5){completions.push(map);return;}if(map[raw]!==-1){fill(raw+1,map,next);return;}for(const value of next){const fresh=map.slice();fresh[raw]=value;fill(raw+1,fresh,next.filter(q=>q!==value));}}fill(0,hmap,indices.slice(sz,5));for(const flow of completions){const hmap=flow;const keyed=rest.map(x=>[A.reduce((s,a)=>s*5+hmap[mat[a][x]],0),x]).sort((a,b)=>a[0]-b[0]);const s=keyed.map(x=>x[0]);if(new Set(s).size!==s.length){repeated[tag]++;continue;}
 const e=[];for(let b=1;b<s.length;b++)for(let a=0;a<b;a++)e.push(hmap[mat[keyed[a][1]][keyed[b][1]]]);const key=eqkey(s,e);if(destination.has(key)&&destination.get(key).id!==id)throw Error('two originals share all normalized coordinates');if(!destination.has(key))destination.set(key,{s,e,id,order:[...A,...keyed.map(q=>q[1])],hmap});if(!roots.has(id))roots.set(id,[tag,[...A]]);}}}
 return {bank,hits,repeated,roots};}
 const cat=catalog(n), records={}; for(const t of shapes){records[t]=[...cat.bank[t].values()].map(c=>[c.s,c.e.join(""),c.id,c.order,c.hmap]);}if(Object.values(cat.repeated).some(n=>n))throw Error("repeated exterior signature");return records; }
function smallRoots(data,shapes){
 const base=collectFrames(data.models,6,shapes),target=collectFrames(data.models,7,shapes);
 const neg=collectFrames({7:Object.entries(data.excludedSeven)},7,shapes);
 const key=(s,e)=>s.join(",")+"|"+e;
 const index=bank=>Object.fromEntries(Object.entries(bank).map(([t,rows])=>[t,new Map(rows.map(r=>[key(r[0],r[1]),r]))]));const pos=index(target),no=index(neg);
 const seeds=new Map;for(const tag of shapes){const adj=new Map();for(const [[a,b],e]of base[tag]){for(const [u,v]of [[a,b],[b,a]]){if(!adj.has(u))adj.set(u,new Map());const d=adj.get(u);d.set(v,(d.get(v)||0)|(1<<Number(e)));}}
 const size=mask=>[0,1,2,3,4].filter(i=>mask&(1<<i)).length;
 for(const [s,e,id,site,hmap]of base[tag]){const [a,b]=s, d=adj.get(a),f=adj.get(b);let budget=0, possible=[];const [little,big]=d.size<=f.size?[d,f]:[f,d];for(const [c,m]of little){const l=big.get(c);if(l){budget+=size(m)*size(l);possible.push([c,d.get(c),f.get(c)]);}}
 if(!seeds.has(id)||budget<seeds.get(id).budget)seeds.set(id,{id,tag,s,e,site,hmap,budget,possible:possible.sort((u,v)=>u[0]-v[0])});}}
 const result={},rejections={};for(const t of shapes)rejections[t]={falseRows:[]};
 let positives=0,negatives=0,other=0,zero=0;const signed=new Set(),passed=new Set();
 for(const row of [...seeds.values()].sort((a,b)=>a.id-b.id)){const {id,tag,s,e,site,hmap,possible,budget}=row,[a,b]=s,inc=[];
 for(const [c,A,B]of possible)for(let ha=0;ha<5;ha++)if(A&(1<<ha))for(let hb=0;hb<5;hb++)if(B&(1<<hb)){const order=[a,b,c].sort((u,v)=>u-v);
 const edge=(x,y)=>x===c?(y===a?ha:hb):y===c?(x===a?ha:hb):Number(e);
 const rim=''+edge(order[0],order[1])+edge(order[0],order[2])+edge(order[1],order[2]),k=key(order,rim),p=pos[tag].get(k),n=no[tag].get(k);if(p&&n)throw Error("positive is signed negative");
 if(p){positives++;passed.add(p[2]);inc.push([c,ha,hb,"target",p[2],p[3],p[4]]);}else if(n){negatives++;signed.add(n[2]);inc.push([c,ha,hb,"signed",n[2],n[3],n[4]]);}else{other++;inc.push([c,ha,hb,"delete",order,rim]);rejections[tag].falseRows.push([order,rim]);}}
 if(inc.length!==budget)throw Error("seed extension count mismatch");if(!inc.length)zero++;
 result[id]={frame:[tag,s,e,site,hmap],cases:inc};}
 return {totalRoots:seeds.size,emptyRoots:zero,positives,negatives,other,signed:[...signed].sort(),targets:[...passed].sort((a,b)=>a-b),roots:result,rejectionInput:{n:6,shapes,records:rejections}};
}
function rejectionInvariants(data,models){const n=data.n, m=n+1, v=m=>Array.from({length:m},(_,i)=>i);function toMat(rows,size){const M=v(size).map(()=>Array(size).fill(-1));let z=0;for(let i=0;i<size;i++)for(let j=i+1;j<size;j++)M[i][j]=M[j][i]=Number(rows[z++]);return M;}
function anchored(tag,keys,e){const k=tag.length===6?4:5,S=v(n+1),M=S.map(()=>Array(n+1).fill(-1));const A=toMat(tag,k);for(let i=0;i<k;i++)for(let j=0;j<k;j++)M[i][j]=A[i][j];for(let j=0;j<keys.length;j++){let sig=keys[j];for(let i=k-1;i>=0;i--){M[i][k+j]=M[k+j][i]=sig%5;sig=Math.floor(sig/5);}for(let i=0;i<j;i++)M[k+i][k+j]=M[k+j][k+i]=Number(e[j*(j-1)/2+i]);}return M;}
function inv(M,remove=-1){const V=v(M.length).filter(i=>i!==remove),degrees=V.map(i=>{const d=[0,0,0,0,0];for(const j of V)if(i!==j)d[M[i][j]]++;return d;});
const X=v(5),T=X.map(h=>degrees.reduce((s,d)=>s+d[h],0)/2),desc=X.map(h=>degrees.map(x=>x[h]).sort((a,b)=>a-b).join(',')),sites=degrees.map(d=>X.map(c=>desc[c]+':'+d[c]).sort().join(';'));const ED=[];for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){const h=M[V[i]][V[j]],a=[degrees[i][h],degrees[j][h]].sort((a,b)=>a-b);const vals=X.map(q=>[desc[q],degrees[i][q],degrees[j][q]].join(":")).sort().join(";"),rev=X.map(q=>[desc[q],degrees[j][q],degrees[i][q]].join(":")).sort().join(";"); ED.push([desc[h],a.join(","),[vals,rev].sort()[0]].join("|"));}return [T.slice().sort((a,b)=>a-b).join(','),desc.slice().sort().join(';'),sites.sort().join('|'),ED.sort().join("#")];}
const sets=[new Set(),new Set(),new Set(),new Set()];for(const [id,w]of models[n])for(const [i,attr] of inv(toMat(w,n)).entries())sets[i].add(attr);
const receipts={},missing=[];for(const tag of data.shapes){const bad=data.records[tag].falseRows;const rows=[];for(const [s,e]of bad){let cert;const mat=anchored(tag,s,e);for(let strength=0;strength<4&&!cert;strength++){for(let i=0;i<m;i++){const x=inv(mat,i)[strength];if(!sets[strength].has(x)){cert={omission:i,strength,invariant:x};break;}}}if(!cert)missing.push([tag,s,e]);else rows.push([s,e,cert]);}receipts[tag]=rows;}
return {parentCount:models[n].length,uniqueParentInvariants:sets.map(s=>s.size),missing,receipts};}

const [input,positiveOutput,negativeOutput]=process.argv.slice(2);
if(!input||!positiveOutput||!negativeOutput)throw Error("Usage: node reduce.mjs inputs.json roots.json rejections.json");
const raw=fs.readFileSync(input);
if(createHash("sha256").update(raw).digest("hex")!=="9d1befed2dd6c8eb527866ff2883861416d30991597feaab7887b9bcaaaf8087")throw Error("Primary source digest differs");
const data=JSON.parse(raw), shapes=["000012","000123","000122","001213","012344","012210","001222","001220","011223","001200","001230","012234","001023","001123","001122","001212"];
const result=smallRoots(data,shapes), rejected=rejectionInvariants(result.rejectionInput,data.models);
if(result.totalRoots!==data.models[6].length||result.targets.length!==data.models[7].length||rejected.missing.length)throw Error("Retained model or source case is uncovered");
delete result.rejectionInput;
fs.writeFileSync(positiveOutput,JSON.stringify(result)+"\n");fs.writeFileSync(negativeOutput,JSON.stringify(rejected)+"\n");
