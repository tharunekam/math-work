import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const read=n=>fs.readFileSync(fileURLToPath(new URL(n,import.meta.url)),'utf8');
function verifyDirect(tables,fields,evidence){let map=new Map(fields.filter(x=>x.fields?.length).map(x=>[x.id,x]));const lines=new Map(tables.trim().split(/\n/).map(l=>{let [id,_,n,word]=l.trim().split(/\s+/);return[+id,{n:+n,word}];}));
 const one=new Map([['',1n]]),unit=i=>new Map([[String(i),1n]]);
 function plus(a,b,k=1n){let o=new Map(a);for(let [m,x] of b){let z=(o.get(m)||0n)+BigInt(k)*x;if(z)o.set(m,z);else o.delete(m);}return o;}
 function times(a,b){let o=new Map;for(let [u,c] of a)for(let [v,d] of b){let w=[...u,...v].sort().join(''),z=(o.get(w)||0n)+c*d;if(z)o.set(w,z);else o.delete(w);}return o;}
 function power(p,d){if(!Number.isInteger(d)||d<0)throw Error('degree');let a=one;for(let j=0;j<d;j++)a=times(a,p);return a;}
 let counts={roots:0,identities:0,terms:0,mixed_gram_terms:0,conditional_factor_terms:0,max_terms:0},seen=new Set;
 for(let g of evidence){if(seen.has(g.id))throw Error('repeat');seen.add(g.id);let f=map.get(g.id),{n,word}=lines.get(g.id),k=f.k,M=Array.from({length:n},()=>Array(n).fill(0));let j=0;for(let s=0;s<n;s++)for(let t=s+1;t<n;t++)M[s][t]=M[t][s]=+word[j++];if(j!==word.length)throw Error('word');const d=(a,b)=>a===b?new Map:unit(M[a][b]),G=(a,b)=>plus(plus(d(0,a),d(0,b)),d(a,b),-1n);
 const Y=f.primitive_linear_form.reduce((p,s,i)=>plus(p,unit(i),s),new Map),hom=(co,d)=>co.reduce((p,c,i)=>plus(p,times(power(Y,i),power(unit(0),d-i)),c),new Map);
 let factors=f.fields.map(s=>hom(s.defining_factor,s.modulus.length)),expected=new Set(['spectrum:']);for(let c=0;c<f.fields.length;c++)for(let i=1;i<k;i++)expected.add('colour'+i+':'+c);
 const minorCache=new Map;
 for(let c of g.certs){const tag=c.equation+':'+(c.case??'');if(!expected.delete(tag))throw Error('key');const fi=c.case===null?null:f.fields[c.case],degree=fi?Math.max(1,fi.modulus.length-1):f.fields.reduce((s,v)=>s+v.modulus.length,0);let p=one;
 if(!fi){p=factors.reduce(times,one);}else{const i=+c.equation.slice(6),L=BigInt(fi.defining_factor.at(-1));p=plus(hom(fi.ratios[i].map((a,j)=>BigInt(a)*L**BigInt(j)),degree),times(unit(i),power(unit(0),degree-1)),-BigInt(fi.ratios[0][0]));}
 if(c.degree!==degree+c.factors.length)throw Error('total degree');let scale=BigInt(c.multiplier);if(!scale)throw Error('scale');p=plus(new Map,p,scale);for(let fac of c.factors){if((fac.length!==1&&fac.length!==2)||fac.some(i=>!Number.isInteger(i)||i<0||i>=k)||(fac.length===2&&fac[0]===fac[1]))throw Error('zero scale');p=times(p,fac.length===1?unit(fac[0]):plus(unit(fac[0]),unit(fac[1]),-1n));}
 for(let [l,r,m,a] of c.combination){let row;if(l==='F'){if(!fi||c.case!==r)throw Error('unavailable factor');row=factors[r];counts.conditional_factor_terms++;}else{let key=l+'|'+r;if(!minorCache.has(key)){const sub=(l+r).split('').map(Number);if(l.length!==3||r.length!==3||sub.some(i=>!Number.isInteger(i)||i<=0||i>=n))throw Error('bad sites');let mm=[...l].map(i=>[...r].map(j=>G(+i,+j)));let det=new Map;for(let u=0;u<3;u++){let v=(u+1)%3,w=(u+2)%3;det=plus(det,times(mm[0][u],plus(times(mm[1][v],mm[2][w]),times(mm[1][w],mm[2][v]),-1n)));}minorCache.set(key,det);}row=minorCache.get(key);counts.mixed_gram_terms++;}
 let mon=one;for(let j=0;j<k;j++){mon=times(mon,power(unit(j),m%8));m=Math.floor(m/8);}if(m)throw Error('bad monomial');p=plus(p,times(mon,row),-BigInt(a));}
 if(p.size)throw Error('nonzero identity '+JSON.stringify([g.id,tag,[...p].map(([x,v])=>[x,String(v)])]));counts.identities++;counts.terms+=c.combination.length;counts.max_terms=Math.max(counts.max_terms,c.combination.length);}
 if(expected.size)throw Error('omitted');counts.roots++;}if(seen.size!==map.size||[...map.keys()].some(k=>!seen.has(k)))throw Error('incomplete roots');return counts;
}
const dir=new URL('direct-gram/',import.meta.url);
const groups=fs.readdirSync(dir).filter(n=>n.endsWith('.jsonl')).sort().flatMap(n=>read('direct-gram/'+n).trim().split('\n').map(s=>JSON.parse(s)));
console.log(JSON.stringify(verifyDirect(read('../models.tsv'),JSON.parse(read('exact-projective-fields.json')),groups)));
