import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url)));
const blob=id=>execFileSync('git',['cat-file','blob',id],{encoding:'utf8',maxBuffer:5000000});
function facets(root,poly,tri){
 function det(input){const a=input.map(r=>r.map(BigInt));let prev=1n,sign=1n;for(let i=0;i<a.length-1;i++){let k=i;while(k<a.length&&!a[k][i])k++;if(k===a.length)return 0n;if(k!==i){[a[k],a[i]]=[a[i],a[k]];sign=-sign}const pivot=a[i][i];for(let y=i+1;y<a.length;y++)for(let x=i+1;x<a.length;x++)a[y][x]=(a[y][x]*pivot-a[y][i]*a[i][x])/prev;prev=pivot}return sign*a.at(-1).at(-1)}
 const verts=tri.simplices[root].map(x=>poly.vertices[x]),D=det(verts);if(!D)throw Error("zero");
 const gcd=(x,y)=>y?gcd(y,x%y):x;let forms=[];
 for(let i=0;i<10;i++){let row=[];for(let k=0;k<10;k++){let m=verts.filter((_,j)=>j!==i).map(r=>r.filter((_,j)=>j!==k));row.push(det(m)*(D>0n?1n:-1n)*((i+k)%2?-1n:1n));}let div=row.reduce((s,x)=>gcd(s,x<0n?-x:x),0n);forms.push(row.map(x=>Number(x/div)))}
 for(let a=0;a<10;a++)for(let j=0;j<10;j++){let v=forms[a].reduce((s,x,k)=>s+x*verts[j][k],0);if(j===a?v<=0:v!==0)throw Error("basis")}return forms;
}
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




function verifyPartial(root,tree,poly,tri,check){
 const edges=poly.graphs.find(g=>g.key===poly.target).edges,p=tri.simplices[root].map(k=>poly.vertices[k].map(x=>x*256));let leaves=0,open=0,rows=0;
 function scan(q,V){if(q.policies){check(V,q.policies,edges);leaves++;rows+=q.policies.length;return}if(!q.children){open++;return}
 const[i,j]=q.edge;if(!(Number.isSafeInteger(i)&&Number.isSafeInteger(j)&&0<=i&&i<j&&j<10&&q.children.length===2))throw Error("invalid split");
 const m=V[i].map((x,k)=>(x+V[j][k])/2);if(!m.every(Number.isSafeInteger))throw Error("midpoint");let L=V.slice(),R=V.slice();L[j]=m;R[i]=m;scan(q.children[0],L);scan(q.children[1],R)}
 scan(tree,p);return {root,positive_leaves:leaves,open_leaves:open,weighted_coefficients:55*leaves,policy_rows:rows};
}
function overlayCheck(P,T,facets,trees,separ,prefixes,evidence,discover) {
 const ids=[508],autos=[[0,1,2,3,4,5,6,7,8,9],[0,1,4,5,2,3,6,7,9,8],[1,0,3,2,5,4,7,6,8,9],[1,0,5,4,3,2,7,6,9,8]];
 function gcd(a,b){return b?gcd(b,a%b):Math.abs(a)}
 const norm=v=>{let d=v.reduce(gcd,0)||1;return v.map(x=>x/d);};
 const forms={};for(let id of ids){let vv=T.simplices[id].map(i=>P.vertices[i]),ff=facets[id],dd=ff.map((f,j)=>f.reduce((s,x,k)=>s+x*vv[j][k],0)),m=dd.reduce((l,r)=>l/gcd(l,r)*r);forms[id]=ff.map((f,j)=>f.map(x=>x*(m/dd[j])))}
 const source=[];function split(t,vs,path){if(prefixes.includes(path)){source.push({vs,path});return}if(t.policies||!t.children)return;const [i,j]=t.edge,mid=vs[i].map((x,k)=>(x+vs[j][k])/2),a=vs.slice(),b=vs.slice();a[j]=mid;b[i]=mid;split(t.children[0],a,path+"0");split(t.children[1],b,path+"1")}
 split(trees[508],T.simplices[508].map(k=>P.vertices[k].map(x=>x*256)),"");
 function evaluate({vs,path}){
  const used=new Set();const counters={separations:0,cut:0,direct:0,maybe:null};const totals=[];const sorted=ids;
  const matrices={};for(let g=1;g<4;g++)for(let id of ids)matrices[g+","+id]=forms[id].map(f=>vs.map(v=>f.reduce((s,w,k)=>s+w*v[autos[g][k]],0)));
  function rule(rows){if(++counters.separations>80000)throw Error("budget");
    if(rows.some(r=>r.every(x=>x<=0))){counters.cut++;return true}
    let mixed=rows.filter(r=>r.some(x=>x<0)).map(norm);if(!mixed.length||Array.from({length:10},(_,j)=>j).some(j=>mixed.every(r=>r[j]>0)))return false;
    const n=counters.separations;let dual=discover?separ(mixed):evidence[path]?.[n];if(!Array.isArray(dual))return false;
    if(discover){(evidence[path]??={})[n]=dual;}else{used.add(n);}
    for(let j=0;j<10;j++)if(dual.reduce((s,[i,w])=>s+BigInt(w)*BigInt(mixed[i][j]),0n)>0n)throw Error("invalid dual");
    if(!dual.length||dual.some(([i,w])=>BigInt(w)<=0n))throw Error("empty dual");counters.cut++;return true;
  }
  function act(g,rows,history){
    if(g===4){counters.maybe=history;return false}
    for(let id of sorted){const F=matrices[g+","+id],r=[...rows,...F];if(rule(r))continue;
      function descend(node,bary,rr,path){
        if(node.policies){counters.direct++;return true}
        if(!node.children)return act(g+1,rr,[...history,[id,path]]);
        const[i,j]=node.edge,d=bary[i].map((x,k)=>x-bary[j][k]);for(let side=0;side<2;side++){const sign=side?d.map(x=>-x):d,r2=[...rr,sign];if(rule(r2))continue;
          const f2=bary.slice();if(!side){f2[i]=d;f2[j]=bary[j].map(x=>2*x)}else{f2[j]=sign;f2[i]=bary[i].map(x=>2*x)}
          if(!descend(node.children[side],f2,r2,path+side))return false;
        }return true;
      }
      if(!descend(trees[id],F,r,""))return false;
    }return true;
  }
  let closed;try{closed=act(1,[],[])}catch(err){if(err.message!=="budget")throw err;closed=null}
  if(!discover&&used.size!==Object.keys(evidence[path]||{}).length)throw Error('unused dual witness');return {path,closed,...counters};
 }
 if(source.length!==prefixes.length)throw Error('source path count');return source.map(evaluate);
}
const pins=read('./bindings.json'),cut=read('./cuts.json'),receipt=read('./review.json');
const poly=JSON.parse(blob(pins.graph_polytope)),tri=JSON.parse(blob(pins.original_simplices));
const source=blob(pins.direct_frozen_508.git_blob);assert.equal(Buffer.byteLength(source),pins.direct_frozen_508.bytes);assert.equal(createHash('sha256').update(source).digest('hex'),pins.direct_frozen_508.sha256);
const tree=JSON.parse(source.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'))[508];
const direct=verifyPartial(508,tree,poly,tri,checkLeaf);assert.deepEqual(direct,receipt.direct);
function unknownPaths(node,start,arr){if(node.policies)return;if(!node.children){arr.push(start);return}unknownPaths(node.children[0],start+'0',arr);unknownPaths(node.children[1],start+'1',arr)}
const all=[];unknownPaths(tree,'',all);assert.deepEqual(all,pins.remaining_paths);
const automorphisms=[[0,1,4,5,2,3,6,7,9,8],[1,0,3,2,5,4,7,6,8,9],[1,0,5,4,3,2,7,6,9,8]];
const edges=poly.graphs.find(g=>g.key===735071281600).edges;
const key=(i,j)=>Math.min(i,j)+','+Math.max(i,j),edgeSet=new Set(edges.map(([i,j])=>key(i,j)));
for(const a of automorphisms){assert.equal(new Set(a).size,10);for(const [i,j] of edges)assert(edgeSet.has(key(a[i],a[j])))}
const result=overlayCheck(poly,tri,{508:facets(508,poly,tri)},{508:tree},null,all,cut,false);
assert(result.every(q=>q.closed===true));assert.deepEqual(result,receipt.regions);
assert.equal(Object.values(cut).reduce((s,r)=>s+Object.keys(r).length,0),receipt.nontrivial_duals);
const old=JSON.parse(blob(pins.original_947_remaining_certificate)),cov=read('../coverage.json');
const ids=[...cov.proper_leaf_cone_roots,...cov.direct_newly_completed,...cov.additional_whole_root_certificates.flatMap(c=>c.roots)];
assert.equal(ids.length,new Set(ids).size);assert.deepEqual(ids.sort((a,b)=>a-b),Object.keys(old.witnesses).map(Number).sort((a,b)=>a-b));
assert.equal(947+ids.length,1006);assert.equal(cov.remaining,0);
console.log(JSON.stringify({terminal_simplices:1006,geometry_donor_508:direct,remaining_regions:result.length,integer_combinations:receipt.nontrivial_duals}));
