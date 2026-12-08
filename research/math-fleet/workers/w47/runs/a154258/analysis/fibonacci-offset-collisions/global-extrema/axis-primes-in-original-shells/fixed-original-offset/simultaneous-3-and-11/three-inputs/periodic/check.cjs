"use strict";
function jointSeedCheck(input){
 const {centers,stages}=input, used=new Set, pk=[],counts=[];let prev=0n,sets=[],CRT=0n,modulus=1n;
 function norm(a,q){return (a%q+q)%q}
 function prime(q){if(!Number.isSafeInteger(q)||q<3||q%2===0)return false;for(let d=3;d*d<=q;d+=2)if(q%d===0)return false;return true}
 function mat(n,q){function mult(A,B){return [(A[0]*B[0]+A[1]*B[2])%q,(A[0]*B[1]+A[1]*B[3])%q,(A[2]*B[0]+A[3]*B[2])%q,(A[2]*B[1]+A[3]*B[3])%q]}let a=[1,1,1,0],r=[1,0,0,1];for(let k=n;k;k=Math.floor(k/2)){if(k%2)r=mult(r,a);a=mult(a,a)}return r}
 function addGate(g){const {q,period,m2,m}=g;if(used.has(q)||!prime(q)||q>55000000||m<=0||m>=q||m*m%q!==m2||!m2)throw Error("bad gate "+q);
 if(mat(period,q).join()!=="1,0,0,1")throw Error("period "+q);
 const Q=BigInt(q);function inv(a){let x=1n,y=0n,b=Q;while(b){let t=a/b;[a,b]=[b,a%b];[x,y]=[y,x-t*y]}if(a!==1n)throw Error("inverse");return x}
 CRT+=modulus*norm((BigInt(m)-CRT)*inv(modulus%Q),Q);modulus*=Q;used.add(q);pk.push(g)}
 let totalChecks=0;
 for(const [si,stage] of stages.entries()){const LL=BigInt(stage.period);if(!si){const B=Number(LL);if(B!==15120)throw Error("base");sets=centers.map(([,c])=>Array.from({length:B},(_,i)=>i).filter(i=>(i%3===0)===(c%2===0)).map(BigInt))}else{if(LL!==BigInt(stage.mult)*prev)throw Error("lift");sets=sets.map(arr=>Array.from({length:stage.mult},(_,k)=>arr.map(x=>x+BigInt(k)*prev)).flat())}
 for(const g of stage.additional){addGate(g);const {period,q,m2}=g,P=BigInt(period);if(LL%P)throw Error("period domain");
 const ff=new Map;sets=sets.map((ss,j)=>ss.filter(n=>{const z=Number(n%P);if(!ff.has(z))ff.set(z,mat(z,q)[1]);const v=ff.get(z),[type,c]=centers[j];totalChecks++;return norm(m2+c-(type?v*v:v),q)!==0}))}
 for(let t=0;t<centers.length;t++)if(sets[t].map(String).join()!==stage.residues[t].map(String).join())throw Error("stream "+si+" "+t);
 counts.push(sets.map(s=>s.length));prev=LL}
 const L=prev,H=L/2n,ideal=[[3n,L-3n],[4n,H-4n,H+4n,L-4n],[1n,2n,H-2n,H-1n,H+1n,H+2n,L-2n,L-1n],[],[],[],[5n,H-5n,H+5n,L-5n],[]];for(let j=0;j<8;j++)if(sets[j].join()!==ideal[j].join())throw Error("not minimal");
 for(const e of input.exceptions){if(e.new_gate){if(L%BigInt(e.new_gate.period))throw Error("late period");addGate(e.new_gate)}const g=pk.find(z=>z.q===e.divisor);if(!g||norm(g.m2+e.delta,g.q))throw Error("exception "+e.delta)}
 if(input.exceptions.map(e=>e.delta).sort((a,b)=>a-b).join()!== "-286,-150,-82,-66,-56,-54,-50,-42,-40,-24,-16,-8,-4,-2,2,4,6,10,18,20")throw Error("missing exceptions");
 for(const g of pk)if(CRT%BigInt(g.q)!==BigInt(g.m))throw Error("CRT");
 let A=L;while(A%2n===0n)A/=2n;if(A%41n||A%3n||A%5n||A%7n||(input.indefinite&&A%47n)||L%16n)throw Error("rank prereqs");
 return {period:String(L),odd_part:String(A),prime_factors:pk.length,modulus_digits:String(modulus).length,modulus:String(modulus),root_residue:String(CRT),finite_term_checks:totalChecks,survivors:sets.map(s=>s.map(String)),stage_counts:counts,exception_divisors:input.exceptions.map(({delta,divisor})=>[delta,divisor])}
}
const fs=require("node:fs"),path=require("node:path");
console.log(JSON.stringify(jointSeedCheck(JSON.parse(fs.readFileSync(path.join(__dirname,"eight-stream-seed.json"),"utf8"))),null,2));
