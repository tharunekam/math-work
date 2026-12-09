'use strict';
// Enumerate every line over F_{p^2}, including eigenlines that first appear
// after extending the residual base field. T has third order and Q²=-I.
const results=[];
for(const p of [113,127,131,137]){
 const m=x=>(x%p+p)%p;let non=2;const squares=new Set(Array.from({length:p},(_,i)=>m(i*i)));while(squares.has(non))non++;
 const enc=(a,b)=>m(a)+p*m(b),dec=x=>[x%p,Math.floor(x/p)],plus=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a+c,b+d);},neg=x=>{const[a,b]=dec(x);return enc(-a,-b);},mul=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a*c+non*b*d,a*d+b*c);};
 let a,b;for(let i=0;i<p&&a===undefined;i++)for(let j=0;j<p;j++)if(m(i*i-i*j+j*j)===p-1){a=i;b=j;break;}
 const T=[[0,p-1],[1,p-1]],Q=[[a,m(b-a)],[b,m(-a)]],ident=[[1,0],[0,1]];
 const mm=(X,Y)=>X.map((row,i)=>Y[0].map((_,j)=>m(row[0]*Y[0][j]+row[1]*Y[1][j])));
 const eq=(X,Y)=>X.every((row,i)=>row.every((v,j)=>v===Y[i][j]));
 if(!eq(mm(Q,Q),[[p-1,0],[0,p-1]])||!eq(mm(Q,T),mm(mm(T,T),Q)))throw Error('dicyclic relations');
 const apply=(A,x,y)=>[plus(mul(A[0][0],x),mul(A[0][1],y)),plus(mul(A[1][0],x),mul(A[1][1],y))];
 const fixed=(A,x,y)=>{let[X,Y]=apply(A,x,y);return mul(x,Y)===mul(y,X);};
 let tw=0,both=0;
 for(let s=-1;s<p*p;s++){let x=s<0?0:1,y=s<0?1:s;if(fixed(T,x,y)){tw++;if(fixed(Q,x,y))both++;}}
 if(tw!==2||both!==0)throw Error('invariant line');results.push({p,extension:'degree 2',lines:p*p+1,wildEigenlines:tw,commonInvariantLines:both});
}
console.log(JSON.stringify(results));
