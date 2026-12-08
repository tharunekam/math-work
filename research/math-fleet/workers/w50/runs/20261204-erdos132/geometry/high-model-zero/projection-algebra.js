'use strict';
function projectionAlgebra(F){
  const {add,sub,mul,prim,quo,gcd}=F,one=[1n],zero=[];
  function trim(a){while(a.length&&!a.at(-1).length)a.pop();return a;}
  function vnormalize(a){a=trim(a);while(a.length&&!a[0].length)a.shift();return a;}
  // Each factor is a monomial binomial which vanishes only on a forbidden old-chord collision.
  // Both its leading and constant coefficient are monomials. Shift u exponents in every row
  // to implement division over Laurent integers, where both coefficients are units.
  function divideBinomial(rows,{a,b,sign}){if(rows.length<=b)return null;const pending=rows.map(p=>new Map(p.map((c,i)=>[i,c]).filter(w=>w[1]))),q=[];for(let j=pending.length-1;j>=b;j--){const c=pending[j],k=j-b;q[k]=c;const r=pending[k];for(const [l,w] of c){const n=(r.get(l+a)||0n)+BigInt(sign)*w;if(n)r.set(l+a,n);else r.delete(l+a);}}if(pending.slice(0,b).some(r=>r.size))return null;const t=Math.min(...q.flatMap(r=>[...r.keys()]));if(!Number.isFinite(t))throw Error('empty quotient');return q.map(r=>{const p=[];for(const [i,c] of r){while(p.length<=i-t)p.push(0n);p[i-t]=c;}return p;});}
  function collisionFactors(H){
    const keys=new Map(),uv=new Set();function insert(x,y){if(!y){if(x)uv.add(Math.abs(x));return;}if(y<0){x=-x;y=-y;}const put=(a,b,sign)=>keys.set([a,b,sign].join(),{a,b,sign});if(y===2&&x%2===0){put(-x/2,1,1);put(-x/2,1,-1);}else put(-x,y,1);}
    for(const [a,b] of H)insert(a,b);
    for(let j=0;j<H.length;j++)for(let i=0;i<j;i++)for(const s of [-1,1])insert(H[j][0]+s*H[i][0],H[j][1]+s*H[i][1]);
    return {horizontal:[...keys.values()],vertical:[...uv]};
  }
  function saturate(rows,binoms){rows=vnormalize(rows);if(!rows.length)return [];for(const f of binoms){let q;while((q=divideBinomial(rows,f)))rows=q;}return rows;}
  function arrayContent(a){return a.reduce((h,p)=>gcd(h,p),[]);}
  function stripVertical(p,forbidden){if(!p.length)return [];while(p.length>1&&!p[0])p=p.slice(1);for(const f of forbidden)p=F.without(p,f);return prim(p);}
  // The determinant of the Sylvester matrix uses only additions and multiplications in Z[u].
  function resultant(a,b){if(!a.length||!b.length)return [];const m=a.length-1,n=b.length-1,N=m+n;if(!N)return [1n];const rows=[];for(const [eq,count] of [[a,n],[b,m]])for(let j=0;j<count;j++){const row=Array.from({length:N},()=>[]);for(let i=0;i<eq.length;i++)row[i+j]=eq[i];rows.push(row);}
    let layer=new Map([[0,[1n]]]);for(const row of rows){const next=new Map();for(const [mask,c] of layer)for(let i=0;i<N;i++){if((mask>>i&1)||!row[i].length)continue;let inv=0;for(let z=mask>>(i+1);z;z&=z-1)inv^=1;const k=mask|(1<<i),p=mul(c,row[i]);next.set(k,inv?sub(next.get(k)||zero,p):add(next.get(k)||zero,p));}layer=next;}return prim(layer.get((1<<N)-1)||[]);}
  return {saturate,collisionFactors,arrayContent,stripVertical,resultant};
}
module.exports={projectionAlgebra};
