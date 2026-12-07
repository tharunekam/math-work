'use strict';
function plane(ref,natural,logBounds){const n=ref.n,P=BigInt(ref.permanent),Q=BigInt(natural),logUnit=1n<<70n,S=1000000000n,w=ref.weights.map(BigInt),den=P*logUnit,fl=(a,b)=>a/b-(a%b<0n?1n:0n),b=Array.from({length:n},(_,i)=>i<ref.inner.length?ref.inner[i]:i);if(w[0]!==0n||w.reduce((a,y)=>a+y,0n)!==BigInt(n)*P||new Set(b).size!==n)throw Error('occupancy identity');
let z=P*logBounds(P,Q)[0];for(let i=1;i<n;i++)z+=w[i]*logBounds(BigInt(i),BigInt(b[i]))[0];
const small=x=>{const y=Number(x);if(!Number.isSafeInteger(y))throw Error('unsafe tangent');return y;};
return {base:small(fl(z*S,den)),cost:Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>!i||!j?0:small(fl(w[i]*S*logBounds(BigInt(j),BigInt(i))[0],den))))};}
module.exports={plane};
