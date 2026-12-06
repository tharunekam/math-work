function quarticVerification(){
 const trim=a=>{while(a.length&&!a[a.length-1])a.pop();return a};
 const scale=(a,k)=>trim(a.map(x=>x*k)), add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n))),sub=(a,b)=>add(a,scale(b,-1n));
 function mul(a,b){if(!a.length||!b.length)return [];let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return trim(r)}
 const sq=a=>mul(a,a);
 function divrem(a,b){let q=[];a=a.slice();while(a.length>=b.length){let n=a.length-b.length;if(a.at(-1)%b.at(-1))throw Error('Nonintegral quotient');q[n]=a.at(-1)/b.at(-1);a=sub(a,Array(n).fill(0n).concat(scale(b,q[n])))}return [Array.from(q,x=>x??0n),a]}
 function exact(a,b){const [q,r]=divrem(a,b);if(r.length)throw Error('Inexact division');return q}
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function primitive(a){if(!a.length)return a;let g=a.reduce(gcd,0n);if(a.at(-1)<0n)g=-g;return a.map(x=>x/g)}
 function pgcd(a,b){a=primitive(a);b=primitive(b);while(b.length){while(a.length>=b.length){const d=a.length-b.length;a=primitive(sub(scale(a,b.at(-1)),Array(d).fill(0n).concat(scale(b,a.at(-1)))))}[a,b]=[b,a]}return a}
 function oddPart(a){let g=pgcd(a,a.slice(1).map((v,i)=>v*BigInt(i+1))),w=exact(primitive(a),g),z=[1n],j=1;while(w.length>1){let h=pgcd(w,g);if(j%2)z=mul(z,exact(w,h));w=h;g=exact(g,h);j++}return primitive(z)}
 const one=[1n],B=[2n,0n,1n],D=[1n,0n,1n],T=[0n,1n,0n,1n],J=sub(sq(T),one),Q=add(sub(sq(B),B),one),G=add(sub(sq(B),scale(B,3n)),one),blocks=[D,[1n,2n,1n,1n],[-1n,2n,-1n,1n]],C=blocks.reduce(mul,one);
 const S=[one,mul(B,Q),mul(mul(B,J),G),mul(mul(J,Q),G)];
 // Substitution proves each square congruence. Independent signs below prove exhaustion.
 function solveCRT(rs){const mat=[];for(let k=0;k<3;k++){const mod=blocks[k];const cols=Array.from({length:8},(_,i)=>divrem(Array(i).fill(0n).concat([1n]),mod)[1]);for(let j=0;j<mod.length-1;j++)mat.push(cols.map(c=>c[j]??0n).concat([rs[k][j]??0n]))}
 let prev=1n;for(let i=0;i<7;i++){if(!mat[i][i]){let j=i+1;while(j<8&&!mat[j][i])j++;if(j===8)throw Error('singular');[mat[i],mat[j]]=[mat[j],mat[i]]}const a=mat[i][i];for(let j=i+1;j<8;j++)for(let k=8;k>i;k--){const v=a*mat[j][k]-mat[j][i]*mat[i][k];if(v%prev)throw Error('nonexact elimination');mat[j][k]=v/prev}prev=a}const sol=Array(8).fill(0n);for(let i=7;i>=0;i--){let v=mat[i][8];for(let j=i+1;j<8;j++)v-=mat[i][j]*sol[j];if(v%mat[i][i])throw Error('nonintegral solution');sol[i]=v/mat[i][i]}return trim(sol)}
 const mods=blocks.slice(1);
 function inverse(a,m){const n=m.length-1; // Multiplication in the cubic quotient
 const cols=Array.from({length:n},(_,i)=>divrem(Array(i).fill(0n).concat(a),m)[1]);const [a0,b,c]=cols;
 const A=a0[0]??0n,D0=a0[1]??0n,G0=a0[2]??0n,B0=b[0]??0n,E=b[1]??0n,H=b[2]??0n,C0=c[0]??0n,F=c[1]??0n,I=c[2]??0n;
 const determinant=A*(E*I-F*H)-B0*(D0*I-F*G0)+C0*(D0*H-E*G0);
 return trim([E*I-F*H,F*G0-D0*I,D0*H-E*G0].map(x=>{if(x%determinant)throw Error('nonintegral unit');return x/determinant}))}
 const solutions=[],degrees=[];for(let i=0;i<4;i++){const ur=sub(sq(B),B);const pos=mods.map(m=>i===0||i===3?one:i===1?inverse(ur,m):divrem(mul(Q,inverse(ur,m)),m)[1]);const hs=[];for(let j=0;j<4;j++){const R=solveCRT([one,...pos.map((v,k)=>scale(v,(j>>k)&1?-1n:1n))]);if(R.length>8)throw Error('Degree');const H=exact(sub(mul(S[i],sq(R)),one),C);hs.push(H.length-1);if(H.length<=7)solutions.push(H.map(String).join(','))}degrees.push(hs)}
 const trials=[];for(let j of [0,1,3]){let twiceN;if(j===0)twiceN=mul(mul([0n,0n,1n],D),sq(sub(one,scale(B,2n))));else twiceN=mul(mul([0n,0n,1n],D),j===1?Q:G);const h=exact(sub(twiceN,[2n]),B);const F=[one,B,C].map(x=>add([2n],mul(x,h))).reduce(mul);trials.push([j,oddPart(F).length-1])}
 const aux=scale(mul(B,sub(B,[2n])),4n),auxOdd=oddPart([one,B,C].map(x=>add(one,mul(x,aux))).reduce(mul)).length-1;
 return {degrees,solutions,trials,auxOdd}
}
const actual=quarticVerification();
const degrees=[[-1,4,4,4],[10,12,12,2],[16,18,18,16],[6,18,18,18]];
const xs=['','0,-2,3,-2,1','0,2,3,2,1','0,0,8,0,4','1,0,1','-2,0,1,0,2,0,1'];
if(JSON.stringify(actual.degrees)!==JSON.stringify(degrees)||JSON.stringify(actual.solutions)!==JSON.stringify(xs)||
  actual.auxOdd!==10||actual.trials.some(row=>row[1]!==14))throw Error('Mixed-height verification failed');
console.log(actual);
