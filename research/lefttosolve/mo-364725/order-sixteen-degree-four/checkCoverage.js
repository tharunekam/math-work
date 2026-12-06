const assert=require('node:assert/strict');
const choose=(xs,k)=>k===0?[[]]:xs.flatMap((x,i)=>choose(xs.slice(i+1),k-1).map(y=>[x,...y]));
const triples=choose([0,1,2,3,4,5],3), pairs=choose([0,1,2,3],2);
const cofaces=(I,E)=>choose(I,2).map(P=>P.join(',')+'|'+E.join(','));
const rows=(I,E)=>choose(I,2).flatMap(P=>E.map(x=>P.join(',')+'|'+x));
const inter=(a,b)=>a.filter(x=>b.includes(x));
let pairTests=0,tripleTests=0,scalarTests=0;
const exceptions=triples.flatMap(I=>pairs.map(E=>[I,E]));
for(let i=0;i<exceptions.length;i++)for(let j=i+1;j<exceptions.length;j++){
 const [I,E]=exceptions[i],[J,D]=exceptions[j];
 const shared=inter(cofaces(I,E),cofaces(J,D)).length;
 const overlap=inter(rows(I,E),rows(J,D)).length;
 assert(shared<=1);
 if(!shared){assert(overlap<=1||overlap===3);if(overlap===3)assert.deepEqual(I,J);}
 else {assert.equal(new Set([...I,...J]).size,4);assert.deepEqual(E,D);}
 pairTests++;
}
for(let i=0;i<triples.length;i++)for(let j=i+1;j<triples.length;j++)for(let k=j+1;k<triples.length;k++){
 const A=triples[i],B=triples[j],C=triples[k];
 if(inter(A,B).length===2&&inter(A,C).length===2&&inter(B,C).length===2&&inter(inter(A,B),C).length<2)
 assert.equal(new Set([...A,...B,...C]).size,4);
 tripleTests++;
}
for(let s=0;s<=7;s++)for(let d=0;d<=7;d++)for(let t=0;t<=7;t++){
 if(s+d+t===7&&s+2*d+3*t===9){assert(2*s+d>=12);scalarTests++;}
}
console.log(JSON.stringify({pairTests,tripleTests,scalarTests,status:"passed"}));
