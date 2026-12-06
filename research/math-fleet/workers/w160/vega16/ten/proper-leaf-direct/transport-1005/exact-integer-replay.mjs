import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {dirname,join} from 'node:path';
import assert from 'node:assert/strict';
const here=dirname(fileURLToPath(import.meta.url));
function original(id){return JSON.parse(execFileSync('git',['cat-file','blob',id],{encoding:'utf8',maxBuffer:32000000}));}

function exactAudit(poly,tri,node,proof) {
 const require=(truth,msg)=>{if(!truth)throw Error(msg)};
 const action=[[0,1,4,5,2,3,6,7,9,8],[1,0,3,2,5,4,7,6,8,9],[1,0,5,4,3,2,7,6,9,8]];
 const verts=tri.simplices[508].map(i=>poly.vertices[i].map(BigInt));
 const sum=a=>a.reduce((s,x)=>s+x,0n);
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b!==0n)[a,b]=[b,a%b];return a;};
 // Fraction-free Gaussian elimination on [V | I].  The right block ultimately equals det(V) V^-1, up to scaling.
 const mat=verts.map((r,i)=>[...r,...Array.from({length:10},(_,k)=>BigInt(k===i))]);
 for(let i=0;i<10;i++){let j=mat.findIndex((r,l)=>l>=i&&r[i]!==0n);require(j>=i,"singular");
   [mat[i],mat[j]]=[mat[j],mat[i]];for(let x=0;x<10;x++){if(x===i||mat[x][i]===0n)continue;
     const a=mat[i][i],b=mat[x][i],row=mat[x].map((v,k)=>a*v-b*mat[i][k]);const d=row.reduce(gcd,0n);
     mat[x]=row.map(z=>z/d);}}
 const den=mat.map((r,i)=>r[i]).reduce((s,x)=>{x=x<0n?-x:x;return s/gcd(s,x)*x;},1n);
 const invers=Array.from({length:10},(_,k)=>mat.map((r,i)=>r[10+k]*(den/r[i])));
 for(let i=0;i<10;i++)for(let j=0;j<10;j++)require(dot(invers[i],verts[j])===(i===j?den:0n),"reciprocal");
 const allOpen=[];
 function midpointTree(t,V,path){if(t.policies)return;if(!t.children){allOpen.push([path,V]);return;}const[i,j]=t.edge,M=V[i].map((v,k)=>{require((v+V[j][k])%2n===0n,"imprecise midpoint");return(v+V[j][k])/2n;});for(let b=0;b<2;b++){let v=V.slice();v[b?i:j]=M;midpointTree(t.children[b],v,path+b);}}
 midpointTree(node,verts.map(r=>r.map(x=>x*256n)),"");
 require(JSON.stringify(allOpen.map(a=>a[0]).sort())===JSON.stringify(Object.keys(proof).sort()),"six original regions");
 const proofs=[];
 for(const [path,V] of allOpen){
    const ev=proof[path];let visited=0,cuts=0,bound=0,ends=0;
    const constraints=action.map(per=>invers.map(f=>V.map(v=>dot(f,per.map(i=>v[i])))));
    function impossible(rows){visited++;if(rows.some(r=>r.every(x=>x<=0n))) {bound++;return true;}
      const a=ev[String(visited)];if(a===undefined)return false;
      const mixed=rows.filter(r=>r.some(x=>x<0n)).map(r=>{const d=r.reduce(gcd,0n);return r.map(x=>x/d);});
      require(a.length>0,"empty");const coeff=a.map(([n,w])=>{require(Number.isSafeInteger(n)&&n>=0&&n<mixed.length&&BigInt(w)>0n,"dual index");return[n,BigInt(w)];});
      for(let k=0;k<10;k++)require(sum(coeff.map(([n,w])=>mixed[n][k]*w))<=0n,"dual not separating");cuts++;return true;}
    function automorphism(i,old){require(i<3,"all three images admissible");const F=constraints[i];const rows=[...old,...F];if(impossible(rows))return;
      function pathSplit(t,A,r){if(t.policies){ends++;return;}if(!t.children){automorphism(i+1,r);return;}
       const[x,y]=t.edge;for(let e=0;e<2;e++){const[a,b]=e?[y,x]:[x,y];const s=A[a].map((z,j)=>z-A[b][j]);const rr=[...r,s];if(impossible(rr))continue;const B=[...A];B[a]=s;B[b]=A[b].map(z=>2n*z);pathSplit(t.children[e],B,rr);}}
      pathSplit(node,F,rows);}
    automorphism(0,[]);require(cuts===Object.keys(ev).length,"unused dual");proofs.push({path,visited,duals:cuts,elementary:bound,positive:ends});}
 return proofs;
}

const bindings=JSON.parse(fs.readFileSync(join(here,"bindings.json")));
const proof=JSON.parse(fs.readFileSync(join(here,"cuts.json")));
const result=exactAudit(original(bindings.graph_polytope), original(bindings.original_simplices),
  original(bindings.direct_frozen_508.git_blob)[508], proof);
const expected=JSON.parse(fs.readFileSync(join(here,"exact-integer-results.json")));
assert.deepEqual(result,expected);
console.log(JSON.stringify(result));
