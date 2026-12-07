'use strict'
// node replay.cjs
const Y=47,ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
const bands=[[17,19],[29,31,37]]
const bi=ps.map(p=>bands.findIndex(z=>z.includes(p)))
const table=new Map(),truth=[],sz=1<<ps.length
let total=0n
for(let m=0;m<sz;m++){
 let a=1n,b=1n,w=1n,c=0,hist0=0,hist1=0
 for(let j=0;j<ps.length;j++){const p=BigInt(ps[j]);if(m&(1<<j)){
  a*=p-1n;b*=p;if(bi[j]<0)c|=1<<j;else if(bi[j]===0)hist0|=1<<j;else hist1|=1<<j
 }else w*=p-1n}
 if(5n*a<=3n*b||5n*47n*a>=146n*b)continue
 total+=w;truth.push([[c,hist0,hist1],w])
}
function add(m,k,w){m.set(k,(m.get(k)||0)+w)}
function ent(m){let out=0;for(const q of m.values())if(q)out-=q*Math.log(q);return out}
const margins=[new Map(),new Map(),new Map()],hist=[new Map(),new Map(),new Map(),new Map()]
let empty=0
for(const [xs,w] of truth){const q=Number(w)/Number(total);for(let j=0;j<3;j++)add(margins[j],xs[j],q);for(let j=0;j<=3;j++)add(hist[j],xs.slice(0,j).join(','),q)
 if(xs[1]===0&&xs[2]===0)empty+=q
}
const tc=margins.reduce((v,m)=>v+ent(m),0)-ent(hist[3])
const chain=[1,2].map(j=>ent(margins[j])+ent(hist[j])-ent(hist[j+1]))
if(Math.abs(tc-chain[0]-chain[1])>1e-10)throw Error('block chain')
const deg=new Map()
for(const [v,w] of truth)if(v[1]===0&&v[2]===0)add(deg,v[0],Number(w)/Number(total)/empty)
let tv=0
for(const [v,w] of truth){const p=Number(w)/Number(total),q=v[1]||v[2]?0:deg.get(v[0]);tv+=Math.abs(p-q)/2}
if(Math.abs(tv-(1-empty))>1e-10)throw Error('TV of all-empty component')
const k=4,lam=[0.1,0.2,0.3,0.4],n=240,m=160
const diag=Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>1+((i*73+j*67+17)%123)))
let dz=diag.flat().reduce((a,b)=>a+b)
for(const row of diag)for(let j=0;j<m;j++)row[j]/=dz
const maxRow=Math.max(...diag.map(row=>row.reduce((a,b)=>a+b)))
const marg=(len,seed)=>{let a=Array.from({length:len},(_,i)=>1+((i*19+seed*17)%31));let s=a.reduce((v,w)=>v+w);return a.map(v=>v/s)}
const left=lam.map((_,l)=>marg(n,l+4)),right=lam.map((_,l)=>marg(m,l+6))
let ov=0
for(let t=0;t<n;t++)for(let u=0;u<m;u++)if(Math.abs(t-u)<=1){
 let p=0;for(let l=0;l<k;l++)p+=lam[l]*left[l][t]*right[l][u]
 ov+=Math.min(diag[t][u],p)
}
if(ov>3*Math.sqrt(maxRow*k)+1e-12)throw Error('diagonal overlap')
const rnd=x=>+x.toFixed(10)
console.log(JSON.stringify({Y,bands,actual_states:truth.length,three_block_total_correlation:rnd(tc),chain_infos:chain.map(rnd),occupied_probability:rnd(1-empty),TV_all_empty:rnd(tv),synthetic_diagonal_overlap:rnd(ov),Cauchy_Schwarz_bound:rnd(3*Math.sqrt(maxRow*k))},null,2))
