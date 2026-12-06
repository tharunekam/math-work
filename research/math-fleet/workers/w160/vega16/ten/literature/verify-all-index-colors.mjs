import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
function vega(i){let k=3*i-1,edges=[];for(let u=0;u<k;u++){for(let v=u+1;v<k;v++)if(v-u>=i&&v-u<2*i)edges.push([u,v]);for(let t of u<i?[0,3]:u<2*i?[1,4]:[2,5])edges.push([u,k+t]);}for(let j=0;j<6;j++){edges.push([k+j,k+(j+1)%6],[k+j,k+6+j%2]);}edges.push([k+6,k+7]);return {n:k+8,edges};}
function coloredBounded(mask,edges,H,deleted,colors) {
 const n=16,N=H.n,active=Array.from({length:n},(_,i)=>i).filter(i=>(mask>>>i)&1),neighbors=Array.from({length:n},()=>[]),lo=new Uint32Array(N),hi=new Uint32Array(N);
 for(const [u,v] of edges)if((mask>>>u)&(mask>>>v)&1){neighbors[u].push(v);neighbors[v].push(u)}
 for(const [u,v] of H.edges){if(u===deleted||v===deleted)continue;const mark=(u,v)=>v<32?lo[u]|=1<<v:hi[u]|=1<<(v-32);mark(u,v);mark(v,u)}
 const L=[0,0,0],R=[0,0,0];for(let j=0;j<N;j++)if(j!==deleted){if(j<32)L[colors[j]]|=1<<j;else R[colors[j]]|=1<<(j-32)}
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 const assign=new Int16Array(n).fill(-1);
 let colorings=0,states=0;
 function hom(left,dl,dr){
   states++; if(!left)return true;
   let u=-1,count=100,degrees=-1;
   for(let i of active)if((left>>>i)&1){const size=pop(dl[i])+pop(dr[i]);if(!size)return false;if(size<count||size===count&&neighbors[i].length>degrees){u=i;count=size;degrees=neighbors[i].length}}
   const leftNext=left^(1<<u);
   for(let part=0;part<2;part++){for(let q=part?dr[u]:dl[u];q;q&=q-1){let v=32*part+31-Math.clz32(q&-q);
     const a=dl.slice(),b=dr.slice();let ok=true;for(let w of neighbors[u])if((leftNext>>>w)&1){const l=a[w]&=lo[v],h=b[w]&=hi[v];if((l|h)===0){ok=false;break}}
     if(ok&&hom(leftNext,a,b))return true;
   }}return false;
 }
 function rec(k){if(k===active.length){colorings++;const al=new Uint32Array(n),ar=new Uint32Array(n);for(let v of active){al[v]=L[assign[v]];ar[v]=R[assign[v]]}return hom(mask,al,ar);}const u=active[k];for(let kcol=0;kcol<3;kcol++)if(neighbors[u].every(v=>assign[v]!==kcol)){assign[u]=kcol;const ok=rec(k+1);assign[u]=-1;if(ok)return true}return false}
 return {found:rec(0),colorings,states};
}
const target=vega(17),colors=Array.from({length:50},(_,i)=>Math.floor(i/17)).concat([-1,2,0,1,0,1,1,0]);
const input=read('./deletion-chromatic-barrier.json').three_colorable.map(x=>x.mask),source=read('./both-representatives.json').registered_edges;
const minimal=input.filter(m=>!input.some(n=>n!==m&&(m&n)===n));
for(const [i,j] of target.edges)if(i!==50&&j!==50)assert.notEqual(colors[i],colors[j]);
const results=minimal.map(mask=>({mask,...coloredBounded(mask,source,target,50,colors)}));
assert(results.every(r=>!r.found));assert(input.every(m=>minimal.some(n=>(m&n)===n)));
const body={masks:results,total_assignments:results.reduce((s,r)=>s+r.states,0)};
assert.deepEqual(body,read('./all-index-independent-search.json'));console.log(JSON.stringify(body));
