'use strict';

const places=require('./explicit-degree16-receipt.json').reductions.nonsplit_degree_one_places;

function tangent(diagonal,p){
  const mod=x=>(x%p+p)%p;
  const inv=x=>{let a=1,b=mod(x),n=p-2;while(n){if(n%2)a=mod(a*b);b=mod(b*b);n=Math.floor(n/2);}return a;};
  const Q=new Set([1,2,4,8,9,13,15,16]),n=17;
  const A=diagonal.map((d,i)=>diagonal.map((_,j)=>i===j?d:Number(Q.has(mod17(i-j)))));function mod17(x){return (x%17+17)%17;}
  function rref(M){let r=0;const col=[];for(let j=0;j<M[0].length&&r<M.length;j++){let k=r;while(k<M.length&&!M[k][j])k++;if(k===M.length)continue;[M[k],M[r]]=[M[r],M[k]];let sc=inv(M[r][j]);for(let q=0;q<M[r].length;q++)M[r][q]=mod(M[r][q]*sc);for(let i=0;i<M.length;i++){if(i===r)continue;const c=M[i][j];if(c)for(let q=0;q<M[r].length;q++)M[i][q]=mod(M[i][q]-c*M[r][q]);}col.push(j);r++;}return col;}
  const cp=rref(A),free=Array.from({length:n},(_,i)=>i).filter(i=>!cp.includes(i));
  const kernel=free.map(c=>{const x=Array(n).fill(0);x[c]=1;cp.forEach((j,i)=>x[j]=mod(-A[i][c]));return x;});
  const J=[];for(let i=0;i<free.length;i++)for(let j=i;j<free.length;j++)J.push(kernel[i].map((x,k)=>mod(x*kernel[j][k])));
  const jp=rref(J);const jf=Array.from({length:n},(_,i)=>i).filter(i=>!jp.includes(i));
  const ts=jf.map(c=>{const x=Array(n).fill(0);x[c]=1;jp.forEach((j,i)=>x[j]=mod(-J[i][c]));return x;});
  return {rank:cp.length,kernel_dimension:free.length,jacobian_rank:jp.length,pivots:jp,free_directions:jf,tangent_basis:ts};
}

// Integral upper estimate for Cafure--Matera's error and the exceptional curves.
const d=286n*(2n*8n+1n), planeDegree=286n*17n*16n;
const c=17n;
if((c-1n)**3n>=d||c**3n<d)throw Error('ceiling cube root');
const a=(d-1n)*(d-2n);
const b=5n*c*d**4n+d*(d-1n)+150n*planeDegree;
function enough(q){return q>40755n&&q>6n*d*d&&q>2n*b&&(q-2n*b)**2n>=4n*a*a*q;}
let lo=2n*b,hi=10n**23n;
while(lo+1n<hi){const mid=(lo+hi)/2n;if(enough(mid))hi=mid;else lo=mid;}
if(!enough(hi)||enough(hi-1n))throw Error('cutoff');
const records=places.map(({p,diagonal})=>{
  const t=tangent(diagonal,p);if(t.rank!==12||t.jacobian_rank!==15)throw Error('nontransverse input');
  const separation=[];for(let i=0;i<17;i++)for(let j=i+1;j<17;j++)if(diagonal[i]===diagonal[j]){
    const v=t.tangent_basis.findIndex(x=>x[i]!==x[j]);if(v<0)throw Error('inseparable labels');separation.push([i,j,v]);}
  let e=1;while(!enough(BigInt(p)**BigInt(e)))e++;
  return {p,equal_pairs_and_separating_tangent:separation,first_exponent:e,first_odd:e%2?e:e+1};
});
const result={affine_component_degree:Number(planeDegree),primitive_hypersurface_degree:Number(d),coefficient_sqrt_error:a.toString(),coefficient_linear_error:b.toString(),half_density_threshold:hi.toString(),explicit_primes:records};
console.log(JSON.stringify(result,null,2));
