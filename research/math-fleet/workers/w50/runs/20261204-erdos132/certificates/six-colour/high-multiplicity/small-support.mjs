import {models,canonicalCore,permutations,projectBank,fullMatrix} from '../four-edges/nine-small-shapes.mjs';
import {glueDefect,getSizes,toWord} from '../four-edges/wide-shapes.mjs';
function smallShapes(k,tmax=6){const all=[];for(let t=4;t<=tmax;t++){const edge=[];for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)edge.push([i,j]);const reps=new Map();
 const choose=(start,chosen)=>{if(chosen.length<k){for(let i=start;i<=edge.length-k+chosen.length;i++)choose(i+1,chosen.concat(i));return;}
 const M=Array.from({length:t},()=>Array(t).fill(0));for(const i of chosen){const [x,y]=edge[i];M[x][y]=M[y][x]=1;}const deg=M.map(z=>z.reduce((a,b)=>a+b));if(deg.includes(0))return;
 for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){const common=[];for(let x=0;x<t;x++)if(M[i][x]&&M[j][x])common.push(x);if(common.length>2||M[i][j]&&common.length===2&&M[common[0]][common[1]])return;}
 const classes=[...new Set(deg)].sort((a,b)=>b-a).map(d=>[...Array(t).keys()].filter(i=>deg[i]===d));let best=null,order=[];function canon(j,p){if(j<classes.length){permutations(classes[j],q=>canon(j+1,p.concat(q)));return;}
 const word=edge.map(([a,b])=>M[p[a]][p[b]]).join('');if(best===null||word<best){best=word;order=p;}}canon(0,[]);
 if(!reps.has(best))reps.set(best,{name:k+'e-'+t+'v-'+best,t,edges:edge.filter((_,i)=>best[i]==='1')});};choose(0,[]);all.push(...reps.values());}return all;}function mixedCertificate(M){
 const N=6, monomials=[],pos=new Map();
 for(let i=0;i<N;i++)for(let j=i;j<N;j++)for(let k=j;k<N;k++){pos.set([i,j,k].join(''),monomials.length);monomials.push([i,j,k]);}
 const z=()=>Array(N).fill(0), unit=i=>{const a=z();if(i>=0)a[i]=1;return a};
 const flats=[];for(let i=0;i<N;i++){flats.push({u:unit(i),tag:[i]});for(let j=0;j<i;j++){const a=unit(i);a[j]=-1;flats.push({u:a,tag:[i,j]});}}
 const loc=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>Array.from({length:N},(_,k)=>pos.get([i,j,k].sort().join('')))));
 function addProd(o,a,b,c,sgn){for(let i=0;i<N;i++)if(a[i])for(let j=0;j<N;j++)if(b[j])for(let k=0;k<N;k++)if(c[k])o[loc[i][j][k]]+=sgn*a[i]*b[j]*c[k];}
 function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return Math.abs(a);}
 function norm(v){let g=0;for(const x of v)if(x)g=gcd(g,x);if(!g)return '';if(v.find(x=>x)!==undefined&&v.find(x=>x)<0)g=-g;return v.map(x=>x/g).join(',');}
 const targets=new Map();for(let i=0;i<flats.length;i++)for(let j=i;j<flats.length;j++)for(let k=j;k<flats.length;k++){let a=Array(56).fill(0);addProd(a,flats[i].u,flats[j].u,flats[k].u,1);targets.set(norm(a),[flats[i].tag,flats[j].tag,flats[k].tag]);}
 const ss=[];for(let i=1;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)ss.push([i,j,k]);
 function element(i,j){let v=z();v[M[0][i]]++;v[M[0][j]]++;if(i!==j)v[M[i][j]]--;return v;}
 const G=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>i>0&&j>0?element(i,j):null));
 const orig=[],basis=[],meta=[];
 function gcdI(x,y){while(y){const t=x%y;x=y;y=t;}return x<0n?-x:x;}
 function elim(v,u,j){const a=v[j],b=u[j];for(let q=j;q<v.length;q++)v[q]=b*v[q]-a*u[q];let g=0n;for(let q=j+1;q<v.length;q++)if(v[q])g=gcdI(g,v[q]);if(g>1n)for(let q=j+1;q<v.length;q++)v[q]/=g;}
 function reduce(v,basis){v=v.map(BigInt);for(let j=0;j<56;j++){if(!v[j])continue;if(!basis[j])return {j,v};elim(v,basis[j],j);}return null;}
 const simple=[...targets].map(([p,factors])=>({p:p.split(',').map(Number),factors})).sort((a,b)=>a.p.filter(x=>x).length-b.p.filter(x=>x).length);
 function matched(){for(const t of simple)if(!reduce(t.p,basis))return t;return null;}
 function cert(t){let independent=orig.map((_,j)=>j);function spans(ids){const bs=[];for(const i of ids){let r=reduce(orig[i],bs);if(r)bs[r.j]=r.v;}return !reduce(t.p,bs);}
 for(let j=independent.length-1;j>=0;j--){const q=independent.filter((_,i)=>i!==j);if(spans(q))independent=q;}
 const n=independent.length,bs=[];for(let j=0;j<n;j++){const row=orig[independent[j]].concat(Array.from({length:n},(_,i)=>i===j?1:0));const rr=reduce(row,bs);if(!rr)throw Error('dependent');bs[rr.j]=rr.v;}
 let v=t.p.concat(Array(n).fill(0),[1]).map(BigInt);for(let j=0;j<56;j++)if(v[j]){const u=bs[j].concat([0n]);elim(v,u,j);}if(!v[56+n])throw Error('zero scale');const den=v.at(-1),coeff=v.slice(56,-1).map(x=>-x);for(let i=0;i<56;i++)if(den*BigInt(t.p[i])!==independent.reduce((z,ix,j)=>z+coeff[j]*BigInt(orig[ix][i]),0n))throw Error('identity mismatch');return {factors:t.factors,target:t.p,denominator:String(den),terms:independent.map((ix,j)=>({coefficient:String(coeff[j]),...meta[ix]}))};}
 for(let u=0;u<ss.length;u++)for(let w=u;w<ss.length;w++){const [a,b,c]=ss[u],[i,j,k]=ss[w];
   const p=Array(56).fill(0);for(const [x,y,v] of [[i,j,k],[j,k,i],[k,i,j]]){addProd(p,G[a][x],G[b][y],G[c][v],1);addProd(p,G[a][x],G[b][v],G[c][y],-1);}
   const r=reduce(p,basis);if(r){basis[r.j]=r.v;orig.push(p);meta.push({rows:ss[u],columns:ss[w]});if(orig.length%4===0||orig.length===56){const tar=matched();if(tar)return cert(tar);}}
 }
 const tar=matched();return tar?cert(tar):null;
}
const results={},geometry=new Map(),vs=Array.from({length:12},(_,i)=>i);const pools={};
for(const k of [5,6,7])for(const g of smallShapes(k)){
 const m=12-g.t;for(const n of getSizes(g)){const key=m+'-'+n;if(!pools[key])pools[key]=projectBank(models[n],m);}
 const {survivors,...summary}=glueDefect(g,pools,null,1e9);if(survivors.length!==summary.completions)throw Error('capped candidate output');
 const ids=[];for(const s of survivors){const M=fullMatrix(g,s),key=canonicalCore(M,vs).key;if(!geometry.has(key)){const c=mixedCertificate(M);if(!c)throw Error('no planar obstruction '+key);geometry.set(key,{representative:toWord(M),certificate:c});}ids.push(key);}
 results[g.name]={edges:g.edges,...summary,obstructionClasses:Object.fromEntries([...new Set(ids)].map(key=>[key,ids.filter(v=>v===key).length]))};
}
console.log(JSON.stringify({shapes:results,geometry:Object.fromEntries(geometry)},null,2));
