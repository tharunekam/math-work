function counts(g,poly){
const Q=2**g,exp=new Uint32Array(2*(Q-1)),log=new Int32Array(Q);log.fill(-1);let v=1;for(let i=0;i<Q-1;i++){if(log[v]>=0)return null;exp[i]=exp[i+Q-1]=v;log[v]=i;v*=2;if(v>=Q)v^=poly}if(v!==1)return null;let M=(a,b)=>a&&b?exp[log[a]+log[b]]:0,S=a=>M(a,a),inv=a=>exp[Q-1-log[a]],tr=new Uint8Array(Q);for(let a=0;a<Q;a++){let b=a,x=0;for(let j=0;j<g;j++){x^=b;b=S(b)}if(x>1)throw Error('trace');tr[a]=x}
let downstairs=[1,1,1],upstairs=[0,0,0],H=0,J=0,split=0,cases=0;
let inf=g%3===0?3:0;upstairs.fill(inf);
for(let s=0;s<Q;s++){
 let d=s^1,P=S(s)^s^1;if(!P)continue;let f=M(d,inv(P)),h=s?inv(s)^M(s,inv(P)):null;
 let N=s===0?inf:s===1?3:0;
 if(s>1){let B=M(d,P),p=[0,1,0];for(let j=0;j<g;j++){let c=S(p[2]);p=[S(p[0]),M(B,c),S(p[1])^M(P,c)]}N=(p[0]===0&&p[1]===1&&p[2]===0)?3:0;if(N)split+=3;cases++}
 let chars=[1-2*tr[f],h===null?0:1-2*tr[h],h===null?0:1-2*tr[f^h]];
 for(let z=0;z<3;z++){downstairs[z]+=chars[z];upstairs[z]+=N*chars[z]}
 if(s>1&&tr[f]===0&&tr[h]===1){H++;J+=N}
}
let e=g%2===0?1:0,c=g%3===0?3:0;
let A=downstairs[0]-downstairs[1]-downstairs[2],B=upstairs[0]-upstairs[1]-upstairs[2];
if(4*H!==Q+1-2*e-(1+(-1)**g)+A||4*J!==Q+1-2*e-c*(1+(-1)**g)+B||J%3||split+inf*2+3+2*e!==Q+1)throw Error('compactification');
return {g,primitive:poly,downstairs,upstairs,trace_compatible:H,split_compatible:J/3,irreducible_compatible:H-J/3}}
function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}
function coefficients(sums,genus){let c=[1n];for(let k=1;k<=2*genus;k++){let total=0n;for(let i=1;i<=k;i++)total+=BigInt(sums[i-1])*c[k-i];if(total%BigInt(k))throw Error('Newton');c.push(total/BigInt(k))}
for(let i=0;i<genus;i++)if(c[2*genus-i]!==c[i]*2n**BigInt(genus-i))throw Error('Weil symmetry');
for(let n=2*genus+1;n<=sums.length;n++){let w=BigInt(sums[n-1]);for(let j=1;j<c.length;j++)w+=c[j]*BigInt(sums[n-j-1]);if(w!==0n)throw Error('held-out recurrence');}
return c.map(Number)}
const fields=[];for(let g=1;g<=16;g++)fields.push(counts(g,primitive(g)));
const polynomials={downstairs:[1,2,2].map((k,i)=>coefficients(fields.map(r=>r.downstairs[i]),k)),upstairs:[3,6,6].map((k,i)=>coefficients(fields.map(r=>r.upstairs[i]),k))};
console.log(JSON.stringify({fields,polynomials},null,2));
