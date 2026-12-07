import fs from 'node:fs';
import {canonicalCore} from './nine-small-shapes.mjs';
import {decodeWord} from './wide-shapes.mjs';
function mixedCertificate(M){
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
}function emitCase(index,M,certificate){
 const label=String(index).padStart(2,'0'),chart='chart'+label,term=(i,j)=>i===j?'0':'x '+M[i][j];
 const ar=(a,b)=>'('+term(0,a)+' + '+term(0,b)+' - '+term(a,b)+')';
 const src=['import FourEdgeGeometry','','namespace Erdos132.FourEdgeObstructions','','set_option maxHeartbeats 0','','def '+chart+' : Chart :=','  ['+M.map(row=>'['+row.map(v=>Math.max(0,v)).join(', ')+']').join(',\n   ')+']','','theorem exclude'+label+' (x : Nat → ℝ) (p : Site → ℝ × ℝ)','    (hpos : ∀ i, i < 6 → 0 < x i)','    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)','    (h : ∀ i j, sq (p i) (p j) = entry '+chart+' x i j) : False := by'];
 const ids=[];for(const [j,t] of certificate.terms.entries()){const id='m'+j;ids.push(id);src.push('  have '+id+' := necessary p (entry '+chart+' x) h '+t.rows.concat(t.columns).join(' '));src.push('  change det3 '+t.rows.map(a=>t.columns.map(b=>ar(a,b)).join(' ')).join('\n    ')+' = 0 at '+id);}
 const factors=certificate.factors, sign=factors.filter(f=>f.length===2).length%2?-1n:1n,scale=sign*BigInt(certificate.denominator);
 const fmt=f=>f.length===1?'(x '+f[0]+')':'(x '+f[0]+' - x '+f[1]+')';
 const non=f=>f.length===1?'(ne_of_gt (hpos '+f[0]+' (by decide)))':'(sub_ne_zero.mpr (hdiff '+f[0]+' '+f[1]+' (by decide) (by decide) (by decide)))';
 src.push('  unfold det3 at '+ids.join(' '),'  have hz : ('+scale+' : ℝ) * ('+factors.map(fmt).join(' * ')+') = 0 := by');
 const parts=certificate.terms.map((t,i)=>{const z=BigInt(t.coefficient);return (z<0n?'-':i?'+':'')+' '+(z===1n||z===-1n?'':String(z<0n?-z:z)+' * ')+'m'+i;});src.push('    linear_combination '+parts.join('\n      ').trim());
 src.push('  exact (mul_ne_zero (by norm_num : ('+scale+' : ℝ) ≠ 0)','    (mul_ne_zero (mul_ne_zero '+non(factors[0])+' '+non(factors[1])+') '+non(factors[2])+')) hz','','#print axioms exclude'+label,'','end Erdos132.FourEdgeObstructions','');return src.join('\n');}
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),'utf8'));
const small=read('nine-small-shapes.json'),wide=read('wide-shapes.json');const all=[];
for(const r of Object.values(small))for(const item of r.geometricObstructions)all.push(item.matrix);
for(const cls of [wide.wedge,wide.matching])for(const r of Object.values(cls))for(const item of r.witnesses)all.push(item.m);
function fromKey(key){const mat=Array.from({length:12},()=>Array(12).fill(-1));let t=0;for(let j=1;j<12;j++)for(let i=0;i<j;i++)mat[i][j]=mat[j][i]=+key[t++];return mat;}
const labels=Array.from({length:12},(_,i)=>i),classes=new Map();
for(const w of all){const M=decodeWord(w),norm=canonicalCore(M,labels),key=norm.key,[order,palette]=norm.frames[0];if(!classes.has(key))classes.set(key,{mat:fromKey(key),words:[]});classes.get(key).words.push({word:w,order,palette});}
const records=[];const wd=process.argv.includes('--emit-lean');
for(const [i,key] of [...classes.keys()].sort().entries()){const {mat,words}=classes.get(key),c=mixedCertificate(mat);if(!c)throw Error('missing cubic combination');records.push({key,representative:mat.map((r,i)=>r.slice(i+1).join('')).join(''),words:words.slice().sort((a,b)=>a.word.localeCompare(b.word)),certificate:c});
if(wd){const name='FourEdgeCase'+String(i).padStart(2,'0')+'.lean';fs.writeFileSync(new URL('lean/'+name,import.meta.url),emitCase(i,mat,c));}}
if(all.length!==168||classes.size!==66)throw Error('class census changed');console.log(JSON.stringify(records,null,2));
