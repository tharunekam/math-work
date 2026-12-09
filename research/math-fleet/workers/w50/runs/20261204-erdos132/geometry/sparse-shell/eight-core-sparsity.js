/* Exact geometric witnesses in all rigid eight-site, six-distance pin models. */
'use strict';
const {field}=require('./pin-number-field.js'),{unfold,cmb}=require('./short-pin-extensions.js');
function check(w,sol){
 const F=field(sol.f),L=sol.lengths.map(F.r),D=unfold(w).map(row=>row.map(c=>c<0?F.zero:L[c]));return analyze(F,D);
}
function analyze(F,D){const {add,sub,mul,sq,sc,eq,is0}=F,n=D.length;
 const tri=(i,j,k)=>is0(sub(sc(mul(D[i][j],D[i][k]),4),sq(sub(add(D[i][j],D[i][k]),D[j][k]))));
 const col=[],aps=[];for(const t of cmb(n,3)){const [i,j,k]=t;if(!tri(i,j,k))continue;col.push(t);
  if(eq(D[i][j],D[i][k])||eq(D[i][j],D[j][k])||eq(D[i][k],D[j][k]))aps.push(t);}
 if(aps.length>=2)return {kind:'progressions',witness:aps.slice(0,2)};
 for(let j=0;j<col.length;j++)for(let i=0;i<j;i++){const s=[...new Set([...col[i],...col[j]])];if(s.length===4)return {kind:'line',witness:s};}
 const circ=(i,j,k,l)=>{const a=mul(D[i][j],D[k][l]),b=mul(D[i][k],D[j][l]),c=mul(D[i][l],D[j][k]);return is0(sub(sq(sub(sub(a,b),c)),sc(mul(b,c),4)));};
 for(const t of cmb(n,3)){const [i,j,k]=t;if(tri(i,j,k))continue;const other=[];for(let l=0;l<n;l++)if(!t.includes(l)&&circ(i,j,k,l))other.push(l);
  if(other.length>=2)return {kind:'circle',witness:[...t,...other.slice(0,2)]};}
 return {kind:'open'};
}
module.exports={check,analyze};if(require.main===module){const P=require(process.argv[2]).patterns,Z=require(process.argv[3]).by_pattern;
 for(let i=0;i<P.length;i++)for(const [j,s] of (Z[i].solutions||[]).entries())console.log(JSON.stringify({i,j,...check(P[i],s)}));}
