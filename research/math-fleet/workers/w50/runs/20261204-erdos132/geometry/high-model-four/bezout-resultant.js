'use strict';
// Bezout matrix of (f(x)g(y)-g(x)f(y))/(x-y). Its determinant is the
// Sylvester resultant up to sign and a known power of the larger polynomial's leading coefficient.
function bezoutResultant(F){
 const {add,sub,mul,prim}=F;
 function divExact(p,q){if(!p.length)return [];if(q.length>p.length||!q.length)throw Error('inexact Bezout denominator');const a=p.slice(),n=p.length-q.length,z=Array(n+1).fill(0n);for(let i=n;i>=0;i--){const m=a[i+q.length-1];if(!m)continue;const l=q.at(-1);if(m%l)throw Error('nonintegral Bezout division');z[i]=m/l;for(let j=0;j<q.length;j++)a[i+j]-=z[i]*q[j];}if(a.some(Boolean))throw Error('inexact Bezout division');return z;}
 return function resultant(f,g){if(!f.length||!g.length)return [];if(f.length<g.length)[f,g]=[g,f];const m=f.length-1,n=g.length-1;if(!m)return [1n];const mat=Array.from({length:m},()=>Array.from({length:m},()=>[]));
 for(let i=1;i<=m;i++)for(let j=0;j<i;j++){const a=sub(mul(f[i]||[],g[j]||[]),mul(f[j]||[],g[i]||[]));for(let k=0;k<i-j;k++)mat[i-1-k][j+k]=add(mat[i-1-k][j+k],a);}
 let prev=[1n];for(let k=0;k<m-1;k++){let h=k;while(h<m&&!mat[h][k].length)h++;if(h===m)return [];if(h!==k)[mat[k],mat[h]]=[mat[h],mat[k]];
  const pivot=mat[k][k];for(let i=k+1;i<m;i++)for(let j=k+1;j<m;j++)mat[i][j]=divExact(sub(mul(mat[i][j],pivot),mul(mat[i][k],mat[k][j])),prev);prev=pivot;}
 let out=mat[m-1][m-1];for(let j=n;j<m&&out.length;j++)out=divExact(out,f[m]);return prim(out);
 };
}
module.exports={bezoutResultant};
