function certify(word,n=6,k=5){
const vr=Array.from({length:n},(_,i)=>i),hu=Array.from({length:k},(_,i)=>i),M=vr.map(()=>vr.map(()=>-1));let ix=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)M[i][j]=M[j][i]=word[ix++];
const tags=[],at=new Map();for(let i=0;i<k;i++)for(let j=i;j<k;j++)for(let l=j;l<k;l++){at.set([i,j,l].join(','),tags.length);tags.push([i,j,l]);}
const index=(x,y,z)=>at.get([x,y,z].sort((a,b)=>a-b).join(','));
const key=hu.map(i=>hu.map(j=>hu.map(z=>index(i,j,z))));
function triple(a,b,c){
 const x=Array(tags.length).fill(0);for(const [i,A] of a)for(const [j,B] of b)for(const [l,C] of c)x[key[i][j][l]]+=A*B*C;return x;
}
function lin(o,i,j){const v=Array(k).fill(0);for(const [h,s] of [[M[o][i],1],[M[o][j],1],[M[i][j],-1]])if(h!==-1)v[h]+=s;
 return v.flatMap((c,h)=>c?[[h,c]]:[]);}
const signs=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[2,1,0,-1],[1,0,2,-1],[0,2,1,-1]];
function determinant(o,R,C){
 const T=R.map(i=>C.map(j=>lin(o,i,j))),v=Array(tags.length).fill(0);
 for(const [i,j,k,s] of signs){const w=triple(T[0][i],T[1][j],T[2][k]);w.forEach((e,h)=>v[h]+=s*e);}
 return v;
}
const minors=[],seen=new Set;for(let o=0;o<n;o++){const ids=vr.filter(i=>i!==o),sets=[];for(let i=0;i<ids.length;i++)for(let j=i+1;j<ids.length;j++)for(let l=j+1;l<ids.length;l++)sets.push([ids[i],ids[j],ids[l]]);
 for(let a=0;a<sets.length;a++)for(let b=a;b<sets.length;b++){let R=sets[a],C=sets[b],V=determinant(o,R,C);
 if(!V.some(Boolean))continue;const val=V.find(Boolean)>0?V:V.map(z=>-z);if(seen.has(val.join(',')))continue;seen.add(val.join(','));
 minors.push({o,R,C,V});}}
minors.sort((a,b)=>a.V.filter(Boolean).length-b.V.filter(Boolean).length);
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t;}return a;}
function normalize(z){let g=0n;for(const v of z){g=gcd(g,v);if(g===1n)return z;}return g>1n?z.map(q=>q/g):z;}
const basis=Array(tags.length).fill(null),kept=[];
for(const m of minors){
 let row=m.V.map(BigInt).concat(Array(tags.length).fill(0n));row[tags.length+kept.length]=1n;
 for(let i=0;i<tags.length;i++)if(row[i]!==0n){
  const b=basis[i];if(!b){kept.push(m);basis[i]=normalize(row);break;}
  const x=b[i],y=row[i],g=gcd(x,y),a=x/g,c=y/g;row=normalize(row.map((z,j)=>a*z-c*b[j]));}
 if(kept.length===tags.length)break;
}
const factors=[];for(let i=0;i<k;i++)factors.push([[i,1]]);for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)factors.push([[i,1],[j,-1]]);
let best=null;
for(let i=0;i<factors.length;i++)for(let j=i;j<factors.length;j++)for(let h=j;h<factors.length;h++){
 const F=[factors[i],factors[j],factors[h]],goal=triple(...F);let v=goal.map(BigInt).concat(Array(tags.length).fill(0n),[1n]);
 let success=true;
 for(let t=0;t<tags.length;t++)if(v[t]){
  const b=basis[t];if(!b){success=false;break;}
  const x=b[t],y=v[t],g=gcd(x,y),a=x/g,c=y/g;v=normalize(v.map((z,q)=>a*z-c*(b[q]||0n)));
 }
 if(!success)continue;
 const d=v[2*tags.length],sg=d>0n?1n:-1n,scale=sg*d;
 const ts=kept.flatMap((m,j)=>{const c=-sg*v[tags.length+j];return c?[{base:m.o,rows:m.R,cols:m.C,coefficient:c.toString()}]:[];});
 const score=ts.length*100000+ts.reduce((a,t)=>a+t.coefficient.length,0);if(best&&best.score<=score)continue;
 const rerun=Array(tags.length).fill(0n);for(const t of ts)determinant(t.base,t.rows,t.cols).forEach((v,z)=>rerun[z]+=BigInt(t.coefficient)*BigInt(v));
 if(!goal.every((v,z)=>scale*BigInt(v)===rerun[z]))throw Error('invalid recovered witness');
 best={score,scale:scale.toString(),factors:F.map(f=>[f[0][0],f.length===1?0:f[1][0]+1]),terms:ts};
}
if(!best)return {rank:kept.length,number_of_minors:minors.length,certificate:null};
delete best.score;return {rank:kept.length,number_of_minors:minors.length,certificate:best};
}
import {readFileSync} from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('./twelve-signed-and-337-embeddings.json',import.meta.url)));
const patterns=new Map(packet.patterns.map(p=>[p.id,p]));
for(const row of patterns.values()){
 const regenerated=certify(row.word);
 if(JSON.stringify(regenerated.certificate)!==JSON.stringify(row.certificate))throw Error('cubic identity mismatch '+row.id);
}
const idx=(n,i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return a*(2*n-a-1)/2+b-a-1;};
for(const w of packet.terminal_embeddings){
 if(w.word.length!==45||new Set(w.sites).size!==6||new Set(w.hues).size!==5||w.sites.some(i=>i<0||i>=10)||w.hues.some(i=>i<0||i>=5))throw Error('bad embedding');
 const x=patterns.get(w.pattern);
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)if(Number(w.word[idx(10,w.sites[i],w.sites[j])])!==w.hues[x.word[idx(6,i,j)]])throw Error('edge mismatch');
}
console.log(JSON.stringify({patterns:patterns.size,terms:packet.patterns.reduce((a,x)=>a+x.certificate.terms.length,0),embeddings:packet.terminal_embeddings.length,verified_edge_equalities:15*packet.terminal_embeddings.length}));
