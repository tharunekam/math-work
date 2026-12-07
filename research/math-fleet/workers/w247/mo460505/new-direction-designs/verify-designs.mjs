import assert from 'node:assert/strict';
import fs from 'node:fs';

function completeQuadrangles(D){const t=D.map(q=>D.map(r=>q.find(x=>r.includes(x))??-1));let total=0,profile=Array(D.length).fill(0);for(let i=0;i<143;i++)for(let j=0;j<i;j++){const a=t[i][j];if(a<0)continue;for(let k=0;k<j;k++){const b=t[i][k],c=t[j][k];if(b<0||c<0||a===b||a===c||b===c)continue;for(let l=0;l<k;l++){const x=t[i][l],y=t[j][l],z=t[k][l];if(x>=0&&y>=0&&z>=0&&x!==y&&x!==z&&y!==z){total++;profile[i]++;profile[j]++;profile[k]++;profile[l]++;}}}}return{total,profile};}

function squareProfile(B){
 const T=Array.from({length:66},()=>[]),cross=Array.from({length:143},()=>new Uint8Array(143));B.forEach((b,i)=>b.forEach(x=>T[x].push(i)));for(const t of T)for(const i of t)for(const j of t)cross[i][j]=1;
 const profiles=Array.from({length:66},()=>({})),global={};for(let x=0;x<66;x++)for(let y=0;y<x;y++){
 const A=T[x].filter(i=>!B[i].includes(y)),C=T[y].filter(i=>!B[i].includes(x)),Q=A.map(i=>C.reduce((m,j,k)=>m|cross[i][j]<<k,0));let s=0;
 for(let i=0;i<12;i++)for(let j=0;j<i;j++){let v=Q[i]&Q[j],n=0;while(v){v&=v-1;n++;}s+=n*(n-1)/2;}for(const a of [global,profiles[x],profiles[y]])a[s]=(a[s]||0)+1;}
 const tag=q=>Object.entries(q).sort((a,b)=>+a[0]-b[0]).map(v=>v.join(':')).join(',');return{profile:tag(global),colors:profiles.map(tag)};
}

function isomorphisms(A,B,ca,cb,all=true){
 const mk=M=>{const G=Array.from({length:209},()=>[]);M.forEach((r,i)=>r.forEach(x=>{G[x].push(66+i);G[66+i].push(x);}));return G;};
 const X=mk(A),Y=mk(B),dict=[...new Set([...ca,...cb])].sort(),initial=c=>c.map(x=>dict.indexOf(x)).concat(Array(143).fill(dict.length)),maps=[];let nodes=0;
 function rec(a,b){nodes++;while(true){const old=new Set(a).size,tab=new Map;
 const refine=(G,v)=>G.map((r,i)=>{const tag=v[i]+':'+r.map(k=>v[k]).sort((u,w)=>u-w).join(',');if(!tab.has(tag))tab.set(tag,tab.size);return tab.get(tag);});
 a=refine(X,a);b=refine(Y,b);const S=[],T=[];for(let i=0;i<209;i++){(S[a[i]]??=[]).push(i);(T[b[i]]??=[]).push(i);}
 for(let i=0;i<tab.size;i++)if((S[i]?.length||0)!==(T[i]?.length||0))return;
 if(tab.size===209){const m=a.slice(0,66).map(k=>T[k][0]),tag=r=>r.slice().sort((x,y)=>x-y).join(','),blocks=new Set(B.map(tag));if(A.some(r=>!blocks.has(tag(r.map(x=>m[x])))))throw Error('bad isomorphism');maps.push(m);return;}
 if(tab.size>old)continue;const s=S.filter(r=>r.length>1).sort((a,b)=>a.length-b.length||a[0]-b[0])[0],u=s[0];
 for(const v of T[a[u]]){const c=a.slice(),d=b.slice();c[u]=d[v]=tab.size;rec(c,d);if(!all&&maps.length)return;}return;}}
 rec(initial(ca),initial(cb));return {maps,nodes};
}

const inputs=Array.from({length:4},(_,i)=>JSON.parse(fs.readFileSync(new URL('direction-design-'+(i+1)+'.json',import.meta.url))));
const key=b=>b.slice().sort((a,b)=>a-b).join(',');
inputs.push(JSON.parse(fs.readFileSync(new URL('klein-four-design.json',import.meta.url))));
const canonical=new Set(inputs[0].blocks.map(key));
for(const [j,data] of inputs.entries()){
 const {blocks,generators}=data,expectedGroup=j===4?4:12,expectedQuadrangles=j===4?51460:52032;assert.equal(blocks.length,143);const pairs=new Set,inventory=new Set(blocks.map(key));
 for(const row of blocks){assert.equal(new Set(row).size,6);assert.ok(row.every(p=>Number.isInteger(p)&&p>=0&&p<66));for(let i=0;i<6;i++)for(let k=0;k<i;k++){const tag=key([row[i],row[k]]);assert(!pairs.has(tag));pairs.add(tag);}}
 assert.equal(pairs.size,2145);assert.equal(completeQuadrangles(blocks).total,expectedQuadrangles);
 const id=Array.from({length:66},(_,i)=>i),group=[id],seen=new Set([id.join(',')]);
 for(const g of generators){assert.deepEqual([...g].sort((x,y)=>x-y),id);assert(blocks.every(b=>inventory.has(key(b.map(x=>g[x])))));}
 for(let i=0;i<group.length;i++)for(const g of generators){const q=group[i].map(x=>g[x]),k=q.join(',');if(!seen.has(k)){seen.add(k);group.push(q);}}
 assert.equal(group.length,expectedGroup);const colors=squareProfile(blocks).colors,full=isomorphisms(blocks,blocks,colors,colors);assert.equal(full.maps.length,expectedGroup);
 if(j>0&&j<4){const h=data.isomorphismToFirst;assert.deepEqual([...h].sort((x,y)=>x-y),id);assert(blocks.every(r=>canonical.has(key(r.map(x=>h[x])))));}
 console.log(JSON.stringify({design:j+1,points:66,blocks:143,pairs:pairs.size,quadrangles:expectedQuadrangles,fullAutomorphismGroup:full.maps.length,refinementNodes:full.nodes}));
}
