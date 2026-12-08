'use strict';
function verify(x){
 const n=x.rows.length,triples=[],ordinary=[],holes=new Set(x.holes);
 if(n!==15||holes.size!==x.holes.length||x.rows.some((m,v)=>!Number.isInteger(m)||m<0||m>=1<<n||(m>>v&1)))throw Error('rows');
 let A=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(x.rows[i]>>j&1){A++;if(x.rows[j]>>i&1)throw Error('opposition');}
 const mark=new Set;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   const T=[i,j,k],m=T.reduce((a,v)=>a+2**v,0),fork=T.some(v=>T.filter(w=>w!==v).every(w=>x.rows[v]>>w&1));triples.push(m);
   if(holes.has(m)&&fork)throw Error('fork hole');if(!fork&&!holes.has(m)){ordinary.push(m);mark.add(m);}
 }
 if([...holes].some(t=>!triples.includes(t)))throw Error('hole index');
 let quads=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){
   const T=[i,j,k,l],m=T.reduce((a,v)=>a+2**v,0);if(T.every(v=>mark.has(m-2**v)))throw Error('tetrahedron');quads++;
 }
 let result={E:mark.size,H:holes.size,A,F:mark.size-holes.size,triples:triples.length,quads};
 for(const k of ['E','H','A','F'])if(result[k]!==x[k])throw Error('claimed '+k);return result;
}
module.exports=verify;
