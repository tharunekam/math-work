import fs from 'node:fs';
import assert from 'node:assert/strict';
function templates13(){
 const add=(a,b)=>(a+b)%13,orig=[];for(let i=0;i<13;i++)for(const b of [[0,1,4],[0,2,7]])orig.push(b.map(y=>add(i,y)).sort((a,b)=>a-b));let second=null;const sorted=q=>q.slice().sort((a,b)=>a-b).join(',');
 for(let i=0;i<26&&!second;i++)for(let j=0;j<i&&!second;j++)for(let k=0;k<j&&!second;k++)for(let l=0;l<k&&!second;l++){
 const pos=[i,j,k,l],q=pos.map(p=>orig[p]),U=[...new Set(q.flat())];if(U.length!==6||U.some(x=>q.filter(r=>r.includes(x)).length!==2))continue;const old=new Set(q.map(sorted)),pair=new Set(q.flatMap(r=>[[r[0],r[1]],[r[0],r[2]],[r[1],r[2]]].map(sorted))),newB=[];
 for(let a=0;a<6;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){const r=[U[a],U[b],U[c]];if(old.has(sorted(r)))continue;if([[0,1],[0,2],[1,2]].every(([i,j])=>pair.has(sorted([r[i],r[j]]))))newB.push(r.sort((a,b)=>a-b));}
 if(newB.length===4)second=orig.filter((_,i)=>!pos.includes(i)).concat(newB);}
 const pasch=rows=>{let n=0;for(let i=0;i<26;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){const q=[rows[i],rows[j],rows[k],rows[l]],U=[...new Set(q.flat())];if(U.length===6&&U.every(x=>q.filter(r=>r.includes(x)).length===2))n++;}return n;};
 if(!second||pasch(orig)!==13||pasch(second)!==8)throw Error('wrong local plane types');
 return [orig,second];
}

function sectionSearch(B,template,G,first=0,last=Infinity){
 const owner=Array.from({length:66},()=>new Int16Array(66).fill(-1)),bits=B.map(r=>{const m=[0,0,0];for(const x of r)m[x>>>5]|=1<<(x&31);return m;});
 for(const [i,b] of B.entries())for(const x of b)for(const y of b)if(x!==y)owner[x][y]=i;
 const third=Array.from({length:13},()=>new Uint8Array(13));for(const r of template)for(const x of r)for(const y of r)if(x!==y)third[x][y]=r.find(z=>z!==x&&z!==y);
 const reps=[];for(let p=0;p<66;p++)for(let q=0;q<66;q++)if(p!==q&&G.every(g=>66*g[p]+g[q]>=66*p+q))reps.push([p,q]);
 const lut=new Uint8Array(65536);for(let i=1;i<65536;i++)lut[i]=lut[i>>>1]+(i&1);
 const pc=x=>lut[x&65535]+lut[x>>>16],assigned=new Int16Array(13).fill(-1),hits=new Map;let nodes=0,embeddings=0;
 function extend(i,x,v,positions){const w=v.slice();for(let j=0;j<13;j++)if(j!==i&&assigned[j]<0){const k=3*j;w[k+(x>>>5)]&=~(1<<(x&31));for(const a of positions){const m=bits[owner[x][assigned[a]]];if(!m)throw Error('repeated point');
 if(third[i][a]===j){w[k]&=m[0];w[k+1]&=m[1];w[k+2]&=m[2];}else{w[k]&=~m[0];w[k+1]&=~m[1];w[k+2]&=~m[2];}}
 if(!(w[k]|w[k+1]|w[k+2]))return null;}return w;}
 function go(v,pos){nodes++;if(pos.length===13){const a=Array.from(assigned).sort((a,b)=>a-b);hits.set(a.join(','),a);embeddings++;return;}
 let slot=-1,best=67;for(let i=0;i<13;i++)if(assigned[i]<0){const k=3*i,n=pc(v[k])+pc(v[k+1])+pc(v[k+2]);if(n<best){slot=i;best=n;}}
 for(let j=0;j<3;j++){let m=v[3*slot+j];while(m){const bit=m&-m;m^=bit;const x=32*j+31-Math.clz32(bit),w=extend(slot,x,v,pos);if(w){assigned[slot]=x;go(w,pos.concat(slot));assigned[slot]=-1;}}}}
 const start=new Uint32Array(39);for(let i=0;i<13;i++)start.set([0xffffffff,0xffffffff,3],3*i);
 for(const [p,q] of reps.slice(first,last)){const a=extend(0,p,start,[]);assigned[0]=p;const b=extend(1,q,a,[0]);assigned[1]=q;if(b)go(b,[0,1]);assigned[0]=assigned[1]=-1;}
 return{orbits:reps.length,interval:[first,Math.min(last,reps.length)],nodes,embeddings,hits:[...hits.values()]};
}

const read=f=>JSON.parse(fs.readFileSync(new URL(f,import.meta.url),'utf8'));
const id=Array.from({length:66},(_,i)=>i),sections=templates13();
function group(gens){const G=[id],seen=new Set([id.join(',')]);for(let j=0;j<G.length;j++)for(const p of gens){const z=G[j].map(x=>p[x]),k=z.join(',');if(!seen.has(k)){seen.add(k);G.push(z);}}return G;}
function census(name){const {blocks,generators}=read(name),G=group(generators);return sections.map(q=>sectionSearch(blocks,q,G));}
const positiveControls=sections.map(q=>{const B=[...q];for(let i=13;i<66;i++)for(let j=0;j<i;j++)B.push([j,i]);const r=sectionSearch(B,q,[id],0,1);return {nodes:r.nodes,embeddings:r.embeddings,hits:r.hits};});
const r={templates:['cyclic','noncyclic'],alternatingGroup:census('direction-design-1.json'),kleinFour:census('klein-four-design.json'),positiveControls};assert.deepEqual(r,read('section-receipt.json'));console.log(JSON.stringify(r,null,2));
