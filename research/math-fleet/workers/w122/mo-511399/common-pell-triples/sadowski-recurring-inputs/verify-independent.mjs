import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('certificate.json',import.meta.url),'utf8'));

function independentWords(bound,primes) {
 const w=2*bound+1;let words=[];for(let a=-bound;a<=bound;a++)for(let b=-bound;b<=bound;b++)for(let c=-bound;c<=bound;c++){if((a||b||c)<0)continue;for(let t=0;t<4;t++)words.push([a,b,c,t]);}
 const stages=[];
 for(const l of primes){
 const mod=n=>((n%l)+l)%l,inv=[0];for(let i=1;i<l;i++){let a=i,u=1,n=l-2;while(n){if(n%2)u=u*a%l;n=Math.floor(n/2);a=a*a%l;}inv[i]=u;}
 const tables=[];for(let v=0;v<l;v++){
  const poly=coeff=>coeff.reduceRight((h,c)=>mod(h*v+c),0),D=poly([8,10,-1]),N=poly([-8,-6,1]),G=poly([-40,-2,5]),F=poly([64,0,76,0,1]),P=mod(D*6*(v+2)%l*(v-4)%l*F),Q=mod(4*v*D%l*G%l*G);if(!D||!G||!F||!P||!Q||P===Q)continue;
  const shift=mod((P+Q)*inv[3]),A=mod(P*Q-(P+Q)*shift);function add(U,V){if(!U||!V)return U||V;const[x,y]=U,[s,t]=V;let m;if(x===s){if(mod(y+t)===0)return null;m=mod((3*x*x+A)*inv[mod(2*y)]);}else m=mod((y-t)*inv[mod(x-s)]);const z=mod(m*m-x-s);return[z,mod(m*(s-z)-t)];}
  function neg(U){return U&&[U[0],mod(-U[1])];}function code(U){return U?1+U[0]*l+U[1]:0;}
  const T=[null,0,P,Q].map(x=>x===null?null:[mod(x-shift),0]);
  const section=(h,y)=>[mod(G*F%l*(D+h)-shift),mod(G*F%l*y)];
  const gs=[section(0,D**3),section(poly([-56,2,1]),poly([18432,-7680,4224,-288,-336,48])),section(4*N+D,4*(2*N+D)*(3*N+D)%l*(4*N+3*D))];
  function powers(U){const ar=Array(w);ar[bound]=null;for(let k=1;k<=bound;k++){ar[bound+k]=add(ar[bound+k-1],U);ar[bound-k]=neg(ar[bound+k]);}return ar;}
  const [a,b,c]=gs.map(powers),left=new Uint32Array(w*w),right=new Uint32Array(4*w);
  for(let i=0;i<w;i++)for(let j=0;j<w;j++)left[w*i+j]=code(add(a[i],b[j]));
  for(let i=0;i<w;i++)for(let t=0;t<4;t++)right[4*i+t]=code(neg(add(c[i],T[t])));
  tables.push([left,right]);
 }
 words=words.filter(([a,b,c,t])=>{const L=(a+bound)*w+b+bound,R=4*(c+bound)+t;let zero=false,finite=false;for(const[aa,bb]of tables){if(aa[L]===bb[R])zero=true;else finite=true;if(zero&&finite)return false;}return true;});stages.push([l,tables.length,words.length]);
 }return{stages,words};
}

function interpolationCheck(words,prime,maxPower) {
 const p=prime,mod=x=>((x%p)+p)%p;const inv=new Int32Array(p);for(let a=1;a<p;a++)for(let b=1;b<p;b++)if(a*b%p===1){inv[a]=b;break;}
 const values=words.map(()=>[]);for(let v=0;v<p;v++){
  const pol=coeff=>coeff.reduceRight((n,k)=>mod(n*v+k),0),D=pol([8,10,-1]),F=pol([64,0,76,0,1]),G=pol([-40,-2,5]),N=pol([-8,-6,1]),GF=F*G%p,P=mod(6*D*F%p*(v-4)%p*(v+2)),Q=mod(4*D*v%p*G%p*G);if(!D||!P||!Q||P===Q||!GF)continue;
  const T=[null,[0,0],[P,0],[Q,0]],gs=[[0,D*D%p*D], [pol([-56,2,1]),pol([18432,-7680,4224,-288,-336,48])],[4*N+D,4*(2*N+D)*(3*N+D)%p*(4*N+3*D)]].map(([h,k])=>[mod(GF*(D+h)),mod(GF*k)]);
  function add(A,B){if(!A||!B)return A||B;const[x,y]=A,[u,w]=B;let s;if(x===u){if(mod(y+w)===0)return null;s=mod((3*x*x-2*(P+Q)*x+P*Q)*inv[mod(2*y)]);}else s=mod((w-y)*inv[mod(u-x)]);const z=mod(s*s+P+Q-x-u);return [z,mod(s*(x-z)-y)];}
  let scaling=1;for(let i=0;i<maxPower;i++)scaling=scaling*D%p;
  for(let h=0;h<words.length;h++){const w=words[h];let A=T[w[3]];for(let i=0;i<3;i++){const g=w[i]<0?[gs[i][0],mod(-gs[i][1])]:gs[i];for(let k=0;k<Math.abs(w[i]);k++)A=add(A,g);}const x=A?mod(A[0]*inv[D*GF%p]-1):null;values[h].push([v,x===null?null:mod(x*scaling)]);}
 }
 const result=[];for(let i=0;i<words.length;i++){const arr=values[i],non=arr.filter(z=>z[1]===null).length;if(non){result.push({word:words[i],integral:false,infinityCount:non});continue;}const degree=2*maxPower,base=arr.slice(0,degree+1),a=base.map(z=>z[1]);for(let n=1;n<=degree;n++)for(let j=degree;j>=n;j--)a[j]=mod((a[j]-a[j-1])*inv[mod(base[j][0]-base[j-n][0])]);let witness=null;for(const[x,y]of arr.slice(degree+1)){let r=0;for(let j=degree;j>=0;j--)r=mod(a[j]+r*(x-base[j][0]));if(r!==y){witness=x;break;}}result.push({word:words[i],integral:witness===null,witness});}return result;
}

const primes=packet.independentPrimeSieve.stages.map(row=>row[0]);
const result=independentWords(27,primes);
assert.deepEqual(result,packet.independentPrimeSieve);
const final=interpolationCheck(result.words,503,65);
assert.deepEqual(final,packet.independentPrime503);
const good=final.filter(r=>r.integral).map(r=>r.word);
assert.deepEqual(good,packet.remainingPrime101.filter(r=>r.integral).map(r=>r.word));
assert.equal(good.length,7);
console.log(JSON.stringify({primes:primes.length,orientedSurvivors:result.words.length,regular:good}));
