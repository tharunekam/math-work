 const M=1n<<32n,Q=1n<<42n,X=1n<<29n,A=2048n,cap=200000;
const least=new Uint32Array(cap+1),pi=new Uint32Array(cap+1),pr=[];
for(let n=2;n<=cap;n++){if(!least[n]){least[n]=n;pr.push(n);}for(const p of pr){if(p>least[n]||p*n>cap)break;least[p*n]=p;}pi[n]=pr.length;}
const w=[0];for(let n=1;n<=2310;n++)w[n]=w[n-1]+Number([2,3,5,7,11].every(p=>n%p));
const job=(i,n,s)=>1n+BigInt(n)+X*(BigInt(i)+A*BigInt(s));

export function terminalValue(n,i){
  const p=pr[i+4];
  if(i===0)return Math.floor(n/2310)*480+w[n%2310];
  if(n===0)return 0;
  if(n<=p)return 1;
  if(n<cap&&n<=p*p)return pi[n]+1-i-5;
  return undefined;
}
export function cutoff(i){return pr[i+4];}
export function machineReference(x,a,limit=Infinity){
 let word=M*job(a,x,0),steps=0,maxBits=0;
 while(word>=M&&steps<limit){const st=word/M,tail=st/Q,raw=st%Q-1n,acc=word%M,n=Number(raw%X),hi=raw/X,i=Number(hi%A),sign=Number(hi/A),p=pr[i+4];
 const term=(n,i)=>{const p=pr[i+4];if(i===0)return Math.floor(n/2310)*480+w[n%2310];if(!n)return 0;if(n<=p)return 1;if(n<cap&&n<=p*p)return pi[n]+1-i-5;};let v=term(n,i);
 if(v!==undefined)word=(acc+(sign?M-BigInt(v)%M:BigInt(v)))%M+M*tail;
 else {const y=Math.floor(n/p),j=i-1,u=term(y,j);if(i===1){const v=term(n,0)-term(y,0);word=(acc+(sign?M-BigInt(v)%M:BigInt(v)))%M+M*tail;}else if(u!==undefined)word=(acc+(sign?BigInt(u):M-BigInt(u)%M))%M+M*(job(j,n,sign)+Q*tail);else word=acc+M*(job(j,y,1-sign)+Q*(job(j,n,sign)+Q*tail));}
 steps++;if(steps%16===0)maxBits=Math.max(maxBits,word.toString(2).length);
 }return {steps,word:word.toString(),maxBits};

}
