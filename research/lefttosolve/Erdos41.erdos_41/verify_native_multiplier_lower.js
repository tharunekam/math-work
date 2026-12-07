function validateLower(){
 let seed=221723, small=()=>((seed=seed*48271%2147483647)%7)-3;
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],scale=(t,a)=>[t*a[0],t*a[1]], sq=a=>a[0]**2+a[1]**2;
 let matrices=0,edgeTests=0,nonzeroTriples=0;
 for(let m=2;m<=10;m++)for(let repetition=0;repetition<35;repetition++)for(const sign of [-1,1]){
  const c=Array.from({length:m},small);if(!c.some(Boolean))c[0]=1;
  const cn=c.reduce((u,x)=>u+x*x,0);const M=Array.from({length:m},()=>Array.from({length:m},()=>[0,0]));
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){const a=[small(),small()];M[i][j]=a;M[j][i]=scale(sign,a)}
  let norm=0,diag=0,mc=0,exact=0;
  for(let i=0;i<m;i++){let row=[0,0];for(let j=0;j<m;j++){norm+=sq(M[i][j]);diag+=sq(M[i][j])*c[j]**2;row=add(row,scale(c[j],M[i][j]))}mc+=sq(row)}
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){
   let terms=0;
   for(const [a,b,d] of [[i,j,k],[j,i,k],[k,i,j]]){
    const u=scale(c[b],M[a][b]),v=scale(c[d],M[a][d]);
    terms+=2*(u[0]*v[0]+u[1]*v[1]);
   }
   terms+=2*(sq(M[i][j])*c[k]**2+sq(M[j][k])*c[i]**2+sq(M[i][k])*c[j]**2);
   if(terms<0)throw Error("negative triangle");exact+=terms;if(terms)nonzeroTriples++;edgeTests++;
  }
  if(exact!==cn*norm+mc-3*diag)throw Error("triple expansion");matrices++;
 }
 return {complex_symmetric_or_skew_matrices:matrices,tested_triangular_contributions:edgeTests,nonzero_triangular_contributions:nonzeroTriples}
}

console.log(JSON.stringify(validateLower(),null,2));
