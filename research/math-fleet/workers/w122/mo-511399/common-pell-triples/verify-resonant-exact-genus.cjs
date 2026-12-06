'use strict';
// Enumerate every reduced rational trace allowed by the primitive rational-root divisor.
function finiteR(){const out=[];function gcd(a,b){a=Math.abs(a);while(b)[a,b]=[b,a%b];return a}
for(let h=3;h<=31;h+=2){let B=(h*h-1)/2,k=(h-1)/2,tests=0,hits=[];for(let v=1;v<=B-h;v++)if((B-h)%v===0)for(let a=-2*v+1;a<2*v;a++)if(gcd(a,v)===1){let V=BigInt(v),A=BigInt(a),q0=0n,q1=1n;for(let j=0;j<k;j++)[q0,q1]=[q1,A*q1-V*V*q0];let N=BigInt(B-h)*q1-BigInt(B+h)*V*q0,D=BigInt(B)*V**BigInt(k);tests++;if(N===D||N===-D)hits.push([a,v,N===D?1:-1]);}out.push({h,tests,hits});}return out;}
const rows=finiteR();
if (rows.some(r=>r.hits.length)) throw Error('Unexpected rational trace');
const total=rows.reduce((n,r)=>n+r.tests,0);
if (total!==9845) throw Error('Incorrect rational-root census');
console.log(JSON.stringify({rows,total,solutions:0},null,2));
