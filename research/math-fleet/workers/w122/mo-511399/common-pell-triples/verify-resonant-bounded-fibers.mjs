import {root,factor} from '../projective-grids/complete-three-fibers.mjs';
import {congruenceLines} from '../projective-grids/balanced-pell-orbits.mjs';
import {originalClasses} from '../projective-grids/original-class-fields.mjs';

function boundedNorm(D,K,limit,root,congruenceLines,factor) {
 let norms=new Set([String(K)]),steps=0,lines=0;
 if(D===1n){let ds=[1n];for(let[p,e]of factor(Number(K))){let a=[];for(let v of ds){let t=v;for(let i=0;i<=2*e;i++){a.push(t);t*=BigInt(p)}}ds=a;}for(let u of ds){let v=K*K/u;if(u>v||(u+v)%2n)continue;let H=(u+v)/2n;if(H<=limit)norms.add(String(H));}return {norms:[...norms].map(BigInt),steps,lines};}
 const s=root(D);
 for(let[m,z]of congruenceLines(D,K)){lines++;let g=K/root(m),p=-z,q=m,sign=1n,ap=0n,aa=1n,cp=1n,cc=0n;
 for(;;){steps++;let numerator=p+s+(q<0n?1n:0n),a=numerator/q;if(numerator%q!==0n&&(numerator<0n)!==(q<0n))a--;
 [ap,aa]=[aa,a*aa+ap];[cp,cc]=[cc,a*cc+cp];if(g*cc>limit)break;
 p=a*q-p;q=(D-p*p)/q;sign=-sign;if(q!==sign)continue;let H=g*(m*aa+z*cc);if(cc>0n&&H>0n&&H<=limit){if(H*H-D*(g*cc)**2n!==K*K)throw Error('norm');norms.add(String(H))}}}
 return {norms:[...norms].map(BigInt),steps,lines};
}

function resonantFiberSearch(T,boundDigits,lib){
 const {root,congruenceLines,originalClasses,factor}=lib,X=10n**BigInt(boundDigits),v=BigInt(T),z=64n*v*v-208n,A=(v*v-1n)/9n,E=(16n*A-1n)/9n,C=(z+135n)*(z*z+135n*z+3888n)/(648n**2n);
 const abc=[A,E,C],numbers=abc.map(Number);if(abc.some((v,j)=>v<=0n||v>BigInt(Number.MAX_SAFE_INTEGER)||BigInt(numbers[j])!==v))throw Error('input range');const pairs=[[0,1],[0,2],[1,2]],rows=originalClasses(numbers);
 const hits=new Set(),cache=new Map();let steps=0,lines=0,norms=0,possible=0;
 for(let row of rows){const ds=row.ds.map(BigInt),fields=row.D.map(BigInt),i=0,[j,k]=pairs[i],key=fields[i].toString();const a=abc[j],b=abc[k],K=b-a,den=2n*a*b;
 if(!cache.has(key)){const r=boundedNorm(fields[i],K,den*X+a+b,root,congruenceLines,factor);cache.set(key,r.norms);steps+=r.steps;lines+=r.lines;norms+=r.norms.length;}
 for(let H of cache.get(key)){let u=H-a-b;if(u<=0||u%den!==0n)continue;let x=u/den;possible++;if(abc.every((c,j)=>{let f=1n+c*x;return f%ds[j]===0n&&root(f/ds[j])**2n===f/ds[j]}))hits.add(String(x));}}
 return {T,coefficients:numbers,decimalExponent:boundDigits,squareClasses:rows.length,fields:cache.size,continuedFractionLines:lines,continuedFractionSteps:steps,normCandidates:norms,inputCandidates:possible,marks:[...hits].map(BigInt).sort((u,v)=>u<v?-1:1).map(String)};}

const lib={root,factor,congruenceLines,originalClasses};
const run=(Ts,e)=>Ts.map(T=>resonantFiberSearch(T,e,lib));
console.log(JSON.stringify({firstPass:run([62,100,143,181,224,262,305,343,386,424,467],1000),extended:run([181,224,262,305,343,424,467],10000)},null,2));
