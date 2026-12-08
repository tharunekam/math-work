function hexSingleOld(){
 const A=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(x=>x*BigInt(k))),sub=(a,b)=>add(a,sc(b,-1)),mul=(a,b)=>{const z=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const gd=(a,b)=>b?gd(b,a%b):a<0n?-a:a, prim=a=>{if(!a.length)return [];let d=a.reduce(gd,0n);if(a.at(-1)<0n)d=-d;return a.map(x=>x/d);}, key=a=>a.join(','), same=(a,b)=>key(a)===key(b);
 const gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1);a=prim(sub(sc(a,b.at(-1)),Array(h).fill(0n).concat(sc(b,c))));}[a,b]=[b,a];}return a;};
 const quo=(a,b)=>{if(!b.length)throw Error('zero divisor');const z=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral quotient');z[h]=c;a=sub(a,Array(h).fill(0n).concat(sc(b,c)));}if(a.length)throw Error('inexact quotient');return prim(z);};
 const sf=a=>a.length<=1?a:quo(prim(a),gcd(a,a.slice(1).map((v,i)=>v*BigInt(i+1))));
 const unique=v=>[...new Map(v.filter(a=>a.length>1).map(a=>[key(a),a])).values()];
 function restrict(L,eqs){if(eqs.some(a=>!a.length))return L;const eq=unique(eqs.map(sf));if(L===null)return eq;return unique(L.flatMap(f=>eq.map(g=>gcd(f,g))));}
 function exclude(L,bad){if(!bad.length)return [];if(L===null)return null;return unique(L.map(f=>quo(f,gcd(f,bad))));}
 const N=(x,y)=>add(add(mul(x,x),mul(x,y)),mul(y,y));
 function grade(R){const V=R===1?[1,0]:R===3?[1,1]:[2,0],B=[-V[0]-2*V[1],2*V[0]+V[1]],D=[1n,0n,3n],D3=sc(D,3),D9=sc(D,9),[px,py]=V.map((a,i)=>add(sc(D,A[0][i]),[BigInt(a),BigInt(2*B[i]),BigInt(-3*a)]));
 const K=[1,3,4].map(a=>sc(D,a));
 for(const [a,b] of A.slice(1))K.push(add(sc(D,R),add(sc(px,2-2*a-b),sc(py,1-a-2*b))));
 const breaks=[D,...K];for(let i=0;i<8;i++)for(let j=0;j<i;j++)breaks.push(sub(K[i],K[j]));
 const rows=[];
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
 const x=sub(K[c],K[a]),y=add(x,sc(sub(K[a],K[b]),3)),z=sc(K[a],3);let L=restrict(null,[sub(N(sub(x,D3),y),mul(D9,K[a]))]);
 if(L&&L.length===0)continue;
 for(const [i,j] of A.slice(3)){const pred=add(z,add(sc(x,2-2*i-j),sc(y,1-i-2*j)));L=restrict(L,K.map(k=>sub(pred,sc(k,3))));if(L&&!L.length)break;}
 if(L&&!L.length)continue;
 const toP=N(sub(x,sc(px,3)),sub(y,sc(py,3)));L=restrict(L,K.map(k=>sub(toP,mul(D9,k))));
 if(L&&!L.length)continue;
 for(const f of [sub(N(x,y),mul(D3,D3)),...breaks]){L=exclude(L,f);if(L&&!L.length)break;}
 if(L===null||L.length)rows.push({abc:[a,b,c],x,y,L});}
 const factors=[];
 for(const row of rows)for(let f of (row.L||[])){for(let i=0;i<factors.length&&f.length>1;i++){const h=factors[i],d=gcd(f,h);if(d.length<=1)continue;f=quo(f,d);if(!same(h,d)){factors[i]=d;factors.push(quo(h,d));}}if(f.length>1)factors.push(f);}
 const part=factors.map(f=>({f,rows:rows.filter(r=>r.L===null||r.L.some(g=>same(gcd(g,f),f)))}));
 const generic=rows.filter(r=>r.L===null);
 return {rows,part,generic,K,D,D9,N,sub,mul,gcd,sc,restrict,exclude,same,R};
 }
 return {grade};
}
const assert=require('node:assert/strict');
for(const [R,expected] of [[1,7],[3,6],[4,6]]){
 const result=hexSingleOld().grade(R),factors=result.part.map(p=>({polynomial:p.f.map(String),additional:p.rows.length}));
 assert.equal(result.generic.length,0);assert.equal(Math.max(...factors.map(f=>f.additional)),expected);
 for(let i=0;i<result.part.length;i++)for(let j=0;j<i;j++)assert.equal(result.gcd(result.part[i].f,result.part[j].f).length,1);
 console.log(JSON.stringify({oldSquared:R,additionalMax:expected,totalUpper:7+expected,factors}));
}
