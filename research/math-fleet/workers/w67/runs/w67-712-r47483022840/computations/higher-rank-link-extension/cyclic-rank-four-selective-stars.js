"use strict";
function replay(){
 let counts={occupancies:0,obstruction_tests:0,ordered_words:0,weighted_identities:0,periodic_identities:0};
 const assert=(a,msg)=>{if(!a)throw Error(msg)};
 function oldMissing(c){let q=c.length;for(let j=0;j<q;j++)if(c[j]>=2&&c[j]+c[(j+1)%q]>=3&&c[j]+c[(j+1)%q]+c[(j+2)%q]>=4)return true;return false}
 function missing(c,J){let q=c.length;for(let j=0;j<q;j++)if(J(j)&&c[j]===3){if(c[(j+1)%q]===1)return false;if(c[(j+3)%q]===1)return true}return oldMissing(c)}
 function compositions(n,q,f){let c=Array(q).fill(0);function go(i,left){if(i===q-1){c[i]=left;f(c);return}for(let v=0;v<=left;v++){c[i]=v;go(i+1,left-v)}}go(0,n)}
 for(let q=4;q<=9;q++){for(const J of [j=>j===0,j=>j%2===0,j=>j%3===0,j=>true]){let patterns=[];compositions(4,q,c=>{if(missing(c,J))patterns.push(c.slice())});compositions(q+1,q,c=>{counts.occupancies++;let ok=false;for(const p of patterns){counts.obstruction_tests++;if(p.every((v,i)=>v<=c[i])){ok=true;break}}assert(ok,"clique at q="+q)})}}
 function wordSum(N,J){let q=N.length,total=0n,c=Array(q).fill(0);function go(i,w){if(i===4){counts.ordered_words++;if(missing(c,J))total+=w;return}for(let j=0;j<q;j++){c[j]++;go(i+1,w*BigInt(N[j]));c[j]--}}go(0,1n);return total}
 function polynomial(N){let q=N.length;return N.reduce((s,n,j)=>{let a=BigInt(n),b=BigInt(N[(j+1)%q]),c=BigInt(N[(j+2)%q]);return s+a**4n+4n*a**3n*(b+c)+6n*a*a*b*b+12n*a*a*b*c},0n)}
 for(let q=4;q<=16;q++){for(const D of [16,23,31]){let N=Array(q).fill(D);N[1]++;N[3]--;let d=BigInt(D);let delta=q===4?36n*d*d-6n:72n*d*d-24n*d-2n;let baseline=BigInt(q)*27n*d**4n;assert(polynomial(N)===baseline+delta,"poly");assert(wordSum(N,j=>j===0)===baseline+delta-8n*d**3n,"word");counts.weighted_identities++}}
 for(let q of [6,9,12,15]){let N=Array.from({length:q},(_,j)=>[9,15,0][j%3]);let baseline=BigInt(q)*27n*8n**4n;assert(polynomial(N)===baseline,"periodic base");assert(wordSum(N,j=>j%3===0)===baseline-BigInt(q/3)*4n*9n**3n*6n,"periodic words");counts.periodic_identities++}
 return counts;
}
console.log(JSON.stringify(replay(), null, 2));
