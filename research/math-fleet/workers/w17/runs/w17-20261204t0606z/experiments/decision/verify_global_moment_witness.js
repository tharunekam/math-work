#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verify(d) {
 const assert=(v,e)=>{if(!v)throw Error(e)};
 const V=Array.from({length:16},(_,i)=>i),ALL=65535,B=BigInt(d.denominator),D=BigInt(d.weights_denominator),a=d.weights.map(BigInt);
 const indices=m=>V.filter(i=>m>>i&1),sum=x=>x.reduce((a,b)=>a+b,0n);
 const eq=(k,w)=>assert(k===w,"equality: "+k+" vs "+w);
 const N=V.map(i=>V.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0));
 const E=V.flatMap(i=>V.filter(j=>i<j&&literalAdj(i,j)).map(j=>[i,j]));
 eq(E.length,41);eq(a.reduce((s,x)=>s+x,0n),D);eq(B%D,0n);
 const b=a.map(x=>x*B/D),M=V.map(()=>Array(16).fill(0n));let p=0;
 for(const i of V)for(let j=i;j<16;j++)M[i][j]=M[j][i]=BigInt(d.M_upper_triangle_row_order[p++]);
 eq(p,136);eq(d.M_upper_triangle_row_order.length,136);
 const T=Array(65536).fill(0n),ind=[0],bits=Array.from({length:65536},(_,m)=>indices(m));
 for(let m=1;m<=ALL;m++){const t=m&-m;T[m]=T[m^t]+b[31-Math.clz32(t)];if(bits[m].every(i=>!(m&N[i])))ind.push(m);}
 const maxind=ind.filter(m=>V.every(i=>(m>>i&1)||(m&N[i])));
 eq(maxind.length,30);eq(ind.length,443);
 const mx=xs=>xs.reduce((x,y)=>x>y?x:y),alpha=mx(ind.map(m=>T[m])),degree=mx(N.map(m=>T[m]));
 assert(5n*alpha<2n*B && 40000n*degree>13601n*B && 80n*mx(b)<17n*B && 2n*T[255]<=B && T[38144]<=T[27136],"literal weights");
 assert(25n*sum(E.map(([i,j])=>2n*b[i]*b[j]))>4n*B*B,"literal weighted ordered density");
 let n=0;
 function check(z,desc){assert(z,desc);n++}
 for(const i of V){
   eq(sum(M[i]),b[i]);
   for(let j=i;j<16;j++) {
     check(M[i][j]>=0n,"moment sign");
     check(80n*M[i][j]<=17n*(b[i]<b[j]?b[i]:b[j]),"upper cap on both factors");
     check(289n*B+6400n*M[i][j]>=1360n*(b[i]+b[j]),"lifted cap product");
   }
   for(const h of [1n,2n,3n,4n])check(400n*M[i][i]+h*h*B>=40n*h*b[i],"diagonal tangent");
   for(const I of maxind)check(5n*sum(bits[I].map(j=>M[i][j]))<=2n*b[i],"maximal independent multiplier");
   check(2n*sum(bits[255].map(j=>M[i][j]))<=b[i],"core multiplier");
   check(sum(bits[38144].map(j=>M[i][j]))<=sum(bits[27136].map(j=>M[i][j])),"balance multiplier");
 }
 check(50n*sum(E.map(([i,j])=>M[i][j]))>4n*B,"strict ordered density");
 eq(n,985);
 // Direct lifted formula. For K=I intersect N(j), Q is 2*M(E(I))+w(K)-2*M(K,I).
 const Ienergy=bits.map((S,m)=>sum(E.filter(([u,v])=>(m>>u&1)&&(m>>v&1)).map(([u,v])=>2n*M[u][v])));
 function energy(I,j){const K=I&N[j];return Ienergy[I]+T[K]-2n*sum(bits[K].map(u=>sum(bits[I].map(v=>M[u][v]))));}
 let count=0,minOne=null,minTwo=null;
 for(let I=0;I<=ALL;I++) if(2n*T[I]<=B)for(const j of V){
   if((I>>j&1)||2n*(T[I]+b[j])<B)continue;
   count++;
   const x=energy(I,j),pair=x+energy(ALL^(I|1<<j),j);
   assert(25n*x>B&&25n*pair>2n*B,"failed mask "+I+" pivot "+j);
   if(minOne===null||x<minOne)minOne=x;
   if(minTwo===null||pair<minTwo)minTwo=pair;
 }
 eq(count,78660);eq(count,d.eligible_directed_mask_pivots);
 for(const [t,e]of [[d.min_single,minOne],[d.min_paired,minTwo]])eq(BigInt(t[0][0]),e);
 function verifyAttainer(t,paired){
   const [n,I,j]=t[0];assert(!(I>>j&1)&&2n*T[I]<=B&&B<=2n*(T[I]+b[j]),"invalid attainer");
   eq(energy(I,j)+(paired?energy(ALL^(I|1<<j),j):0n),BigInt(n));
 }
 verifyAttainer(d.min_single,false);verifyAttainer(d.min_paired,true);
 return {base_inequalities:n,row_equalities:16,eligible:count,one_num:String(minOne),pair_num:String(minTwo),den:String(B),e0_minus_e1_psd_test_num:String(M[0][0]+M[1][1]-2n*M[0][1])};
}
if(typeof require!=="undefined"&&require.main===module){
 console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
}
