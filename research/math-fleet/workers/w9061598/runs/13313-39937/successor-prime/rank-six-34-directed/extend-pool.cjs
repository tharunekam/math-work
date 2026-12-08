"use strict";
function extendPool(geometry,old,oldGeometry,oldRows,pair,quad){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),pool=geometry.pool,D=pool.reduce((a,x)=>a*BigInt(x),1n),bits=D.toString(2).length,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const baseSet=new Set(old.pool.map(String)),newFixed=pool.filter(q=>!baseSet.has(q)).reduce((a,q)=>a*BigInt(q),1n)**51n,fixed=[];
 for(const z of old.rows){const n=(BigInt(z.base)**64n+1n)/2n,one=pair(BigInt(z.residue),newFixed,n),two=quad(BigInt(z.residue),newFixed,n);if(one!==two)throw Error("fixed Lucas methods disagree");fixed.push({base:z.base,residue:String(one),terminalGcd:String(gcd(n,one-2n)),poolGcd:String(gcd(n,D))})}
 const variable=[];for(const [i,z]of old.variable.entries()){const b=BigInt(z.t);let x=b%D;for(let s=0;s<bits;s++)x=x*x%D;const small=[];
 for(let s=[3,9,9][i];;s++){const k=(b**(2n**BigInt(s))+3n)/4n;if(k>D){small.push({s,larger:true});break}const g=gcd(k,D);small.push({s,gcd:String(g),cofactorBits:(k/g).toString(2).length})}variable.push({base:String(b),terminalGcd:String(gcd(D,x-1n)),small});}
 const previous=new Map(oldRows.map(z=>[String(z.prime),z])),oldSet=new Set(oldGeometry.pool),extra=pool.filter(q=>!oldSet.has(q)).reduce((a,q)=>a*BigInt(q),1n),composed=[];
 for(const q of geometry.discriminants){const z=previous.get(q);if(!z)continue;const one=pair(BigInt(z.residue),extra,C),two=quad(BigInt(z.residue),extra,C);if(one!==two)throw Error("C Lucas methods disagree");composed.push({prime:q,trace:z.trace,residue:String(one),gcd:String(gcd(C,one-2n))})}
 return {poolSize:pool.length,poolBits:bits,gcdC:String(gcd(C,D)),fixedExponentBits:newFixed.toString(2).length,compositionBits:extra.toString(2).length,fixed,variable,composed};
}
module.exports={extendPool};
