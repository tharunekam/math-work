import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const get=oid=>JSON.parse(execFileSync('git',['cat-file','blob',oid],{encoding:'utf8'}));
function facets(root,poly,tri){
 function det(input){const a=input.map(r=>r.map(BigInt));let prev=1n,sign=1n;for(let i=0;i<a.length-1;i++){let k=i;while(k<a.length&&!a[k][i])k++;if(k===a.length)return 0n;if(k!==i){[a[k],a[i]]=[a[i],a[k]];sign=-sign}const pivot=a[i][i];for(let y=i+1;y<a.length;y++)for(let x=i+1;x<a.length;x++)a[y][x]=(a[y][x]*pivot-a[y][i]*a[i][x])/prev;prev=pivot}return sign*a.at(-1).at(-1)}
 const verts=tri.simplices[root].map(x=>poly.vertices[x]),D=det(verts);if(!D)throw Error("zero");
 const gcd=(x,y)=>y?gcd(y,x%y):x;let forms=[];
 for(let i=0;i<10;i++){let row=[];for(let k=0;k<10;k++){let m=verts.filter((_,j)=>j!==i).map(r=>r.filter((_,j)=>j!==k));row.push(det(m)*(D>0n?1n:-1n)*((i+k)%2?-1n:1n));}let div=row.reduce((s,x)=>gcd(s,x<0n?-x:x),0n);forms.push(row.map(x=>Number(x/div)))}
 for(let a=0;a<10;a++)for(let j=0;j<10;j++){let v=forms[a].reduce((s,x,k)=>s+x*verts[j][k],0);if(j===a?v<=0:v!==0)throw Error("basis")}return forms;
}
function verifyTransport(poly,tri) {
 const orbit=[1,0,3,2,5,4,7,6,8,9],edges=poly.graphs.find(g=>g.key===735071281600).edges,E=new Set(edges.map(([i,j])=>Math.min(i,j)+","+Math.max(i,j)));for(const [i,j]of edges)if(!E.has(Math.min(orbit[i],orbit[j])+","+Math.max(orbit[i],orbit[j])))throw Error("graph automorphism");
 const image=tri.simplices[289].map(k=>orbit.map(i=>poly.vertices[k][i]));const checks=[];
 for(const [target,row] of [[289,1],[338,6],[508,6]]){const normal=facets(target,poly,tri)[row],values=image.map(v=>normal.reduce((s,c,i)=>s+c*v[i],0));if(!values.every(w=>Number.isSafeInteger(w)&&w<=0))throw Error("not a separator");checks.push({target,facet:row,normal,values});}
 return {base:1003,source:289,permutation:orbit,strict_interior_exclusions:checks};
}
const got=verifyTransport(get('147a8b576d5cbc480925b2a558ae83a712ed0213'),get('6d0564e4551d907108e911253a353e72c5e126cd'));
const {preceding_commit,reason,...expected}=JSON.parse(readFileSync(new URL('./review.json',import.meta.url)));
assert.deepEqual(got,expected);assert(got.strict_interior_exclusions.every(c=>c.values.some(v=>v<0)));console.log(JSON.stringify(got));
