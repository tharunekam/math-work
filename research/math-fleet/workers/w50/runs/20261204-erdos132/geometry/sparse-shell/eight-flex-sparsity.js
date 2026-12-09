/* Polynomial tests on a flexible pin chart modulo its monic conic in u.
   Each value is P(v)+uQ(v), with rational polynomial coefficients. */
'use strict';
const {clear,gcd}=require('./pin-number-field.js'),{unfold}=require('./short-pin-extensions.js'),{analyze}=require('./eight-core-sparsity.js');
function grade(w,ch){
 const trim=p=>{while(p.length&&p.at(-1)===0n)p.pop();return p;},fr=(a,b)=>{a=trim(a);if(!a.length)return [[],1n];const h=a.reduce(gcd,b)*(b<0n?-1n:1n);return [a.map(x=>x/h),b/h];},
 literal=p=>{const q=clear(p);return fr(q.p,q.den);},O=literal([]),padd=([a,b],[c,d])=>fr(Array.from({length:Math.max(a.length,c.length)},(_,i)=>(a[i]||0n)*d+(c[i]||0n)*b),b*d),pneg=([a,b])=>[a.map(t=>-t),b],
 pmul=([a,b],[c,d])=>{const v=Array(a.length+c.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<c.length;j++)v[i+j]+=a[i]*c[j];return fr(v,b*d);};
 const A=pneg(literal(ch.a)),B=pneg(literal(ch.b)),add=(a,b)=>a.map((q,i)=>padd(q,b[i])),neg=a=>a.map(pneg),sub=(a,b)=>add(a,neg(b)),sc=(v,n)=>v.map(x=>pmul(x,literal([n]))),is0=a=>a.every(([v,_])=>!v.length);
 function mul([p,q],[r,s]){const z=pmul(q,s);return [padd(pmul(p,r),pmul(B,z)),padd(padd(pmul(p,s),pmul(q,r)),pmul(A,z))];}
 const L=ch.L.map(a=>a.map(literal)),F={add,sub,sc,mul,sq:a=>mul(a,a),is0,eq:(a,b)=>is0(sub(a,b))},D=unfold(w).map(row=>row.map(c=>c<0?[O,O]:L[c]));return analyze(F,D);
}
module.exports={grade};if(require.main===module){const P=require(process.argv[2]).patterns,Q=require(process.argv[3]);for(const q of Q)console.log(JSON.stringify({i:q.i,...grade(P[q.i],q)}));}
